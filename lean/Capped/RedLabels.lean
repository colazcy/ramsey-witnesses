import Capped.RedDefs

/-! In eight distinct ordered blocks, a failed cross edge forces the
corresponding base edge. Three such failures on a triple are impossible.
This restricts the forced edges to a short list of ordered patterns. -/

namespace CappedKernelRed
open CappedSemantic

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def translate (a x : Fin 21) : Nat :=
  (x.val + 21 - a.val) % 21

/-- The bits of 20680 are the outgoing neighbours 3, 6, 7, 12 and 14 of
zero. Rotate in a word of width 21. -/
def out (x : Nat) : Nat :=
  ((20680 <<< x) % 2097152) ||| (20680 >>> (21 - x))

private theorem out_spec : ∀ a x y : Fin 21,
    (out (translate a x)).testBit (translate a y) = crossAdj x.val y.val := by
  decide +kernel

/-- Test every bit in a finite mask. Return false if the fuel runs out. -/
def everyBit (f : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | fuel+1, m =>
    if m == 0 then true else
      f m.log2 && everyBit f fuel (m ^^^ (1 <<< m.log2))

/-- A new forced pair must have at least one cross edge to every later
vertex. Intersect the sets of labels satisfying these constraints. -/
def restrict (x : Nat) : List Nat → Nat → Nat
  | [], m => m
  | y :: ys, m =>
    if (out y).testBit x then restrict x ys m
    else restrict x ys (m &&& (out y ||| out x))

private def covers (xs : List Nat) (p : Nat) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j =>
    !(p.testBit (8*i+j)) || !((out xs[i]!).testBit xs[j]!)

/-- The list stores the chosen labels in reverse order. The candidate
mask applies to every position yet to be assigned. -/
private def search : Nat → List Nat → Nat → Bool
  | 0, xs, _ => patterns.any (covers xs.reverse)
  | fuel+1, xs, m =>
    everyBit (fun x => search fuel (x :: xs) (restrict x xs m)) 21 m

private def branch (x : Nat) : Bool :=
  search 6 [x, 0] (restrict x [0] 2097151)

/-- Translating the first label to zero leaves 21 cases for the second.
Check each one separately to bound the kernel's peak memory usage. -/
private theorem checked (x : Fin 21) : branch x.val = true := by
  fin_cases x <;> as_aux_lemma => decide +kernel

theorem everyBit_sound {f : Nat → Bool} {m i fuel : Nat}
    (h : everyBit f fuel m = true) (hi : m.testBit i = true) : f i = true := by
  induction fuel generalizing m with
  | zero =>
    simp only [everyBit, beq_iff_eq] at h
    simp [h] at hi
  | succ fuel ih =>
    rw [everyBit] at h
    split at h
    · rename_i hm
      simp [eq_of_beq hm] at hi
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1,h2⟩ := h
      by_cases hv : m.log2 = i
      · exact hv ▸ h1
      · exact ih h2 (by simp [Nat.shiftLeft_eq, hv, hi])

theorem restrict_sound {x z m : Nat} {ys : List Nat}
    (hm : m.testBit z = true)
    (ht : ∀ y ∈ ys, (out y).testBit x = true ∨ (out y).testBit z = true ∨
        (out x).testBit z = true) :
    (restrict x ys m).testBit z = true := by
  induction ys generalizing m with
  | nil => exact hm
  | cons y ys ih =>
    have ht' := fun w hw => ht w (List.mem_cons_of_mem y hw)
    rw [restrict]
    split
    · exact ih hm ht'
    · rename_i h
      apply ih _ ht'
      simpa [hm] using (ht y (by simp)).resolve_left h

private theorem search_sound (x : Nat → Nat)
    (ht : ∀ i k j, i < k → k < j → j < 8 →
      (out (x i)).testBit (x k) = true ∨ (out (x i)).testBit (x j) = true ∨
        (out (x k)).testBit (x j) = true)
    {k fuel m : Nat} (hk : k + fuel = 8)
    (hm : ∀ j, k ≤ j → j < 8 → m.testBit (x j) = true)
    (hs : search fuel ((List.range k).map x).reverse m = true) :
    ∃ p ∈ patterns, ∀ i j : Fin 8, p.testBit (8*i.val+j.val) = true →
        (out (x i.val)).testBit (x j.val) = false := by
  induction fuel generalizing k m with
  | zero =>
    have : k = 8 := by omega
    subst k
    rw [search, List.reverse_reverse] at hs
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp hs
    refine ⟨p, hp, ?_⟩
    intro i j hij
    have h' := List.all_eq_true.mp (List.all_eq_true.mp h i.val
        (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
    have get (l : Fin 8) : ((List.range 8).map x)[l.val]! = x l.val := by
      rw [getElem!_pos _ _ (by simp)]
      simp
    simpa only [get, hij, Bool.not_true, Bool.false_or, Bool.not_eq_true'] using h'
  | succ fuel ih =>
    rw [search] at hs
    have step := everyBit_sound hs (hm k le_rfl (by omega))
    apply ih (k := k+1) (m := restrict (x k) ((List.range k).map x).reverse m)
    · omega
    · intro j hj hj'
      apply restrict_sound (hm j (by omega) hj')
      intro y hy
      rw [List.mem_reverse, List.mem_map] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact ht i k j (List.mem_range.mp hi) hj hj'
    · simpa only [List.range_succ, List.map_append, List.map_singleton,
        List.reverse_append, List.reverse_singleton, List.singleton_append] using step

theorem noSingletons_of_patterns {r : Recipe} (ht : TriangleFree r) (h : NoPatterns r) :
    NoSingletons r := by
  intro u x hu hx
  let l := fun i : Nat => translate (x 0) (x ⟨i % 8, Nat.mod_lt _ (by decide)⟩)
  have len (i : Nat) : l i < 21 := Nat.mod_lt _ (by decide)
  have l0 : l 0 = 0 := by
    change ((x 0).val + 21 - (x 0).val) % 21 = 0
    omega
  have value (i : Fin 8) : l i.val = translate (x 0) (x i) := by
    simp [l, Nat.mod_eq_of_lt i.isLt]
  have force (i j : Fin 8) (hij : i < j)
      (hc : ¬(out (l i.val)).testBit (l j.val) = true) :
      baseAdj r (u i).val (u j).val = true := by
    rw [value, value, out_spec] at hc
    exact (hx i j hij).resolve_right hc
  have tri (i k j : Nat) (hik : i < k) (hkj : k < j) (hj : j < 8) :
      (out (l i)).testBit (l k) = true ∨ (out (l i)).testBit (l j) = true ∨
        (out (l k)).testBit (l j) = true := by
    refine or_iff_not_imp_left.mpr fun hik' => or_iff_not_imp_left.mpr fun hij' => ?_
    by_contra hkj'
    exact ht (u ⟨i, by omega⟩) (u ⟨k, by omega⟩) (u ⟨j, hj⟩)
      (force _ _ hik hik') (force _ _ hkj hkj') (force _ _ (Nat.lt_trans hik hkj) hij')
  have hs : search 6 ((List.range 2).map l).reverse (restrict (l 1) [0] 2097151) = true := by
    change search 6 [l 1, l 0] _ = true
    rw [l0]
    exact checked ⟨l 1, len _⟩
  have hm (j : Nat) (h2 : 2 ≤ j) (hj : j < 8) :
      (restrict (l 1) [0] 2097151).testBit (l j) = true := by
    have full : ∀ i : Fin 21, (2097151 : Nat).testBit i.val = true := by decide +kernel
    apply restrict_sound (full ⟨l j, len _⟩)
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simpa only [l0] using tri 0 1 j (by decide) h2 hj
  obtain ⟨p,hp,hp'⟩ := search_sound l tri (by decide : 2 + 6 = 8) hm hs
  apply h p hp u hu
  intro i j hij he
  apply force i j hij
  simp [hp' i j he]

end CappedKernelRed
