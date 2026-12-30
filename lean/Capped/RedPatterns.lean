import Capped.RedLabels

/-! Verify that no ordered pattern embeds in the base graph.

Each of the eight positions has a bit mask of possible base vertices.
When a position is assigned, the other masks are restricted by order and
by the forced edges. Search orders can be chosen freely for efficiency. -/

namespace CappedKernelRed
open CappedSemantic CappedRecipes

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

/-- Consecutive 128-bit rows. Only bits representing base edges are used
by the soundness argument. These bits are checked for each recipe. -/
private def pack : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| (pack xs <<< 128)

private def rowAt (a v : Nat) : Nat := a >>> (128 * v)

/-- Position i is in the inclusive interval [i,b-8+i]. -/
private def initial (b : Nat) (i : Fin 8) : Nat :=
  ((1 <<< (b + i.val - 7)) - 1) ^^^ ((1 <<< i.val) - 1)

/-- After assigning vertex v at position i, a later position j needs at
least v+j-i and an earlier position j can use at most v+j-i. In either
case a forced edge requires intersection with the neighbourhood of v. -/
private def restrictAt (a p : Nat) (d : Fin 8 → Nat) (i : Fin 8) (v : Nat)
    (j : Fin 8) : Nat :=
  let hi := i.val.blt j.val
  let gap := v + j.val - i.val
  let interval := if hi then ((d j >>> gap) <<< gap)
                    else (d j &&& ((1 <<< (gap + 1)) - 1))
  let edge := if hi then p.testBit (8*i.val+j.val)
              else j.val.blt i.val && p.testBit (8*j.val+i.val)
  if edge then interval &&& rowAt a v else interval

private def walk (a p : Nat) : List (Fin 8) → (Fin 8 → Nat) → Bool
  | [], _ => false
  | i :: is, d =>
    everyBit (fun v => walk a p is (restrictAt a p d i v)) 128 (d i)

private def orders : List (List (Fin 8)) := [
  [2,7,3,6,5,1,4,0], [2,7,3,5,4,1,6,0], [0,5,4,2,3,6,1,7],
  [0,5,4,2,3,7,6,1], [3,6,4,1,2,5,0,7], [1,6,2,5,4,0,3,7],
  [1,6,5,3,4,0,2,7], [1,6,2,5,4,7,3,0], [1,6,2,5,3,7,4,0],
  [1,6,2,4,3,7,5,0], [0,5,1,4,3,7,6,2], [2,7,3,5,4,0,1,6]
]

private def check (r : Recipe) (k : Fin 12) : Bool :=
  walk (pack r.baseRows) patterns[k.val]! orders[k.val]! (initial r.b)

private theorem spacing {b : Nat} {u : Fin 8 → Fin b} (hu : StrictMono u)
    (i j : Fin 8) (h : i ≤ j) :
    (u i).val + j.val ≤ (u j).val + i.val := by
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := by omega
    rw [this]
  | succ j ih =>
    by_cases he : i = j.succ
    · rw [he]
    have eq : j.succ.val = j.castSucc.val + 1 := rfl
    have prev := ih (by omega)
    have step : (u j.castSucc).val < (u j.succ).val := hu (by omega)
    omega

private theorem initial_valid {b : Nat} {u : Fin 8 → Fin b} (hu : StrictMono u)
    (i : Fin 8) : (initial b i).testBit (u i).val = true := by
  have lo := spacing hu 0 i (by omega)
  have hi := spacing hu i 7 (by omega)
  have h1 : ¬ (u i).val < i.val := by omega
  have h2 : (u i).val < b + i.val - 7 := by omega
  simp [initial, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, h1, h2]

private theorem restrictAt_valid {r : Recipe} {u : Fin 8 → Fin r.b}
    {a p : Nat} {d : Fin 8 → Nat}
    (ha : ∀ v w : Fin r.b, baseAdj r v.val w.val = true →
      (rowAt a v.val).testBit w.val = true)
    (hu : StrictMono u)
    (he : ∀ i j : Fin 8, i < j → p.testBit (8*i.val+j.val) = true →
      baseAdj r (u i).val (u j).val = true)
    (hd : ∀ j, (d j).testBit (u j).val = true) (i j : Fin 8) :
    (restrictAt a p d i (u i).val j).testBit (u j).val = true := by
  by_cases h : i < j
  · have hb : i.val.blt j.val = true := Nat.blt_eq.mpr h
    have hs := spacing hu i j h.le
    have bound : (u j).val ≥ (u i).val + j.val - i.val := by omega
    have sum : (u i).val + j.val - i.val + ((u j).val - ((u i).val + j.val - i.val)) =
        (u j).val := by omega
    simp only [restrictAt, hb, ite_true]
    split
    · rename_i hed
      simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, bound, sum, hd,
        ha _ _ (he i j h hed)]
    · simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, bound, sum, hd]
  · have hb : i.val.blt j.val = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      exact h
    have hs := spacing hu j i (le_of_not_gt h)
    have bound : (u j).val < (u i).val + j.val - i.val + 1 := by omega
    simp only [restrictAt, hb, Bool.false_eq_true, ite_false]
    split
    · rename_i hed
      rw [Bool.and_eq_true, Nat.blt_eq] at hed
      have hadj := he j i hed.1 hed.2
      rw [CappedBaseChecks.base_symmetric] at hadj
      simp [Nat.shiftLeft_eq, bound, hd, ha _ _ hadj]
    · simp [Nat.shiftLeft_eq, bound, hd]

/-- Any embedding supplies an occupied bit at each step. If the search
succeeds, following these bits leads to a contradiction at the empty
list. This works for any choice of the search order. -/
private theorem walk_sound {r : Recipe} {u : Fin 8 → Fin r.b}
    {a p : Nat} {d : Fin 8 → Nat} {order : List (Fin 8)}
    (ha : ∀ v w : Fin r.b, baseAdj r v.val w.val = true →
      (rowAt a v.val).testBit w.val = true)
    (hu : StrictMono u)
    (he : ∀ i j : Fin 8, i < j → p.testBit (8*i.val+j.val) = true →
      baseAdj r (u i).val (u j).val = true)
    (hd : ∀ j, (d j).testBit (u j).val = true)
    (h : walk a p order d = true) : False := by
  induction order generalizing d with
  | nil => contradiction
  | cons i order ih =>
    rw [walk] at h
    exact ih (restrictAt_valid ha hu he hd i) (everyBit_sound h (hd i))

private theorem patterns_of_check {r : Recipe}
    (ha : ∀ v w : Fin r.b, baseAdj r v.val w.val = true →
      (rowAt (pack r.baseRows) v.val).testBit w.val = true)
    (h : ∀ k : Fin 12, check r k = true) : NoPatterns r := by
  intro p hp u hu he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hc := h ⟨i, hi⟩
  change walk _ patterns[i]! _ _ = true at hc
  rw [getElem!_pos patterns i hi] at hc
  exact walk_sound ha hu he (initial_valid hu) hc

theorem r8_16_patterns : NoPatterns r8_16 := by
  apply patterns_of_check
  · decide +kernel
  · intro k
    fin_cases k <;> as_aux_lemma => decide +kernel

theorem r8_17_patterns : NoPatterns r8_17 := by
  apply patterns_of_check
  · decide +kernel
  · intro k
    fin_cases k <;> as_aux_lemma => decide +kernel

theorem r8_18_patterns : NoPatterns r8_18 := by
  apply patterns_of_check
  · decide +kernel
  · intro k
    fin_cases k <;> as_aux_lemma => decide +kernel

theorem r8_20_patterns : NoPatterns r8_20 := by
  apply patterns_of_check
  · decide +kernel
  · intro k
    fin_cases k <;> as_aux_lemma => decide +kernel

theorem r8_21_patterns : NoPatterns r8_21 := by
  apply patterns_of_check
  · decide +kernel
  · intro k
    fin_cases k <;> as_aux_lemma => decide +kernel

end CappedKernelRed
