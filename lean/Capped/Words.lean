import Capped.RedLabels
import Capped.RedIff

/-! Exact enumeration of the normalized words whose forced pairs are
triangle-free. Labels may repeat. -/

namespace CappedKernelRed
open CappedSemantic

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Every increasing triple contains a forward cross edge. -/
def NormalizedWord (x : Fin 8 → Fin 21) : Prop :=
  x 0 = 0 ∧ ∀ i j k : Fin 8, i < j → j < k →
    crossAdj (x i).val (x j).val = true ∨ crossAdj (x i).val (x k).val = true ∨
      crossAdj (x j).val (x k).val = true

private def pack (x : Fin 8 → Fin 21) (pairs : List (Fin 8 × Fin 8)) : Nat :=
  pairs.foldr (fun (i, j) m =>
    if i < j ∧ crossAdj (x i).val (x j).val = false then
      2 ^ (8 * i.val + j.val) ||| m
    else m) 0

/-- Each failed forward edge sets one bit, in the layout of `patterns`. -/
def forcedMask (x : Fin 8 → Fin 21) : Nat :=
  pack x ((List.finRange 8).product (List.finRange 8))

theorem forcedMask_spec (x : Fin 8 → Fin 21) (i j : Fin 8) :
    (forcedMask x).testBit (8 * i.val + j.val) = true ↔
      i < j ∧ crossAdj (x i).val (x j).val = false := by
  have aux (pairs : List (Fin 8 × Fin 8)) :
      (pack x pairs).testBit (8 * i.val + j.val) = true ↔
        (i, j) ∈ pairs ∧ i < j ∧ crossAdj (x i).val (x j).val = false := by
    induction pairs with
    | nil => simp [pack]
    | cons a pairs ih =>
      obtain ⟨k, l⟩ := a
      by_cases h : (i, j) = (k, l)
      · cases h
        simp only [pack, List.foldr_cons] at *
        split <;> simp_all
      · have ne : 8 * k.val + l.val ≠ 8 * i.val + j.val := by
          intro e
          exact h (Prod.mk.injEq _ _ _ _ |>.mpr ⟨by omega, by omega⟩)
        simp only [pack, List.foldr_cons] at *
        split <;> simp [ne, h, ih]
  simpa [forcedMask] using aux ((List.finRange 8).product (List.finRange 8))

private def twice (x : Fin 8 → Fin 21) : Fin 8 → Fin 21 := fun i => 2 * x i

/-- For each representative in the proof notes also take its doubles
and quadruples, reducing the labels modulo 21. -/
private def rows : List (Fin 8 → Fin 21) :=
  (List.finRange patterns.length).flatMap fun k =>
    [labelAt k, twice (labelAt k), twice (twice (labelAt k))]

private def label (x : Fin 8 → Fin 21) (n : Nat) : Nat :=
  (x ⟨n % 8, Nat.mod_lt _ (by decide)⟩).val

private def encode (x : Fin 8 → Fin 21) := (List.range 8).map (label x)

private theorem distinct : rows.Nodup := by
  apply List.Nodup.of_map encode
  decide +kernel

private instance (x : Fin 8 → Fin 21) : Decidable (NormalizedWord x) := by
  unfold NormalizedWord
  infer_instance

private theorem valid : ∀ x ∈ rows, NormalizedWord x := by
  have h : (rows.all fun x => decide (NormalizedWord x)) = true := by decide +kernel
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem masks :
    rows.map forcedMask = patterns.flatMap (fun p => [p, p, p]) := by
  decide +kernel

private theorem encode_inj : Function.Injective encode := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrArg (fun l : List Nat => l[i.val]!) h
  have val (w : Fin 8 → Fin 21) : (encode w)[i.val]! = (w i).val := by
    rw [getElem!_pos _ _ (by simp [encode])]
    simp [encode, label, Nat.mod_eq_of_lt i.isLt]
  simpa only [val] using he

/-- Check membership at the leaves of the same pruned search as in
`RedLabels`, splitting at the second position for kernel reduction. -/
private def check : Nat → List Nat → Nat → Bool
  | 0, xs, _ => (rows.map encode).contains xs.reverse
  | n+1, xs, m =>
    everyBit (fun y => check n (y :: xs) (restrict y xs m)) 21 m

private theorem checked (y : Fin 21) :
    check 6 [y.val, 0] (restrict y.val [0] 2097151) = true := by
  fin_cases y <;> as_aux_lemma => decide +kernel

private theorem complete {x : Fin 8 → Fin 21} (hx : NormalizedWord x) : x ∈ rows := by
  have spec : ∀ a b : Fin 21, (out a.val).testBit b.val = crossAdj a.val b.val := by
    decide +kernel
  have val (i : Nat) (hi : i < 8) : label x i = (x ⟨i, hi⟩).val := by
    simp [label, Nat.mod_eq_of_lt hi]
  have tri (i k j : Nat) (hik : i < k) (hkj : k < j) (hj : j < 8) :
      (out (label x i)).testBit (label x k) = true ∨
      (out (label x i)).testBit (label x j) = true ∨
      (out (label x k)).testBit (label x j) = true := by
    rw [val i (by omega), val k (by omega), val j hj, spec, spec, spec]
    exact hx.2 _ _ _ hik hkj
  have step {k fuel m : Nat} (hk : k + fuel = 8)
      (hm : ∀ j, k ≤ j → j < 8 → m.testBit (label x j) = true)
      (hs : check fuel ((List.range k).map (label x)).reverse m = true) : x ∈ rows := by
    induction fuel generalizing k m with
    | zero =>
      have : k = 8 := by omega
      subst k
      rw [check, List.reverse_reverse, List.contains_iff_mem, List.mem_map] at hs
      obtain ⟨w, hw, he⟩ := hs
      exact encode_inj (show encode w = encode x from he) ▸ hw
    | succ fuel ih =>
      rw [check] at hs
      have child := everyBit_sound hs (hm k le_rfl (by omega))
      apply ih (k := k+1) (m := restrict (label x k) ((List.range k).map (label x)).reverse m)
      · omega
      · intro j hj hj'
        apply restrict_sound (hm j (by omega) hj')
        intro y hy
        rw [List.mem_reverse, List.mem_map] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        exact tri i k j (List.mem_range.mp hi) hj hj'
      · simpa only [List.range_succ, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.singleton_append] using child
  have first : label x 0 = 0 := congrArg Fin.val hx.1
  have second : label x 1 = (x 1).val := rfl
  apply step (show 2 + 6 = 8 from rfl) (m := restrict (label x 1) [0] 2097151)
  · have full : ∀ i : Fin 21, (2097151 : Nat).testBit i.val = true := by decide +kernel
    intro j h2 hj
    apply restrict_sound (by rw [val j hj]; exact full _)
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simpa only [first] using tri 0 1 j (by decide) h2 hj
  · change check 6 [label x 1, label x 0] _ = true
    rw [first, second]
    exact checked (x 1)

private theorem rows_eq :
    {x | NormalizedWord x} = (↑rows.toFinset : Set (Fin 8 → Fin 21)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
  exact ⟨fun h => complete h, valid x⟩

/-- The 36 normalized words give exactly the twelve ordered masks in
`patterns`, with three distinct words in each fibre. -/
theorem normalized_word_counts :
    {x | NormalizedWord x}.ncard = 36 ∧
    forcedMask '' {x | NormalizedWord x} = (↑patterns.toFinset : Set Nat) ∧
    patterns.toFinset.card = 12 ∧
    ∀ p ∈ patterns, {x | NormalizedWord x ∧ forcedMask x = p}.ncard = 3 := by
  refine ⟨?_, ?_, by decide +kernel, ?_⟩
  · rw [rows_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup distinct]
    decide +kernel
  · rw [rows_eq, ← Finset.coe_image, ← List.toFinset_map, masks]
    exact congrArg (fun s : Finset Nat => (↑s : Set Nat)) (by decide +kernel)
  · intro p hp
    have counts : ∀ q ∈ patterns, (patterns.flatMap (fun a => [a, a, a])).count q = 3 := by
      decide +kernel
    have fibre : {x | NormalizedWord x ∧ forcedMask x = p} =
        (↑(rows.toFinset.filter fun x => forcedMask x = p) : Set (Fin 8 → Fin 21)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
      exact and_congr_left' (Set.ext_iff.mp rows_eq x)
    rw [fibre, Set.ncard_coe_finset, List.filter_toFinset,
      List.toFinset_card_of_nodup (distinct.filter _)]
    have h := counts p hp
    rw [← masks, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at h
    have eq (a : Nat) : (a == p) = decide (a = p) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simpa only [Function.comp_def, eq] using h

end CappedKernelRed
