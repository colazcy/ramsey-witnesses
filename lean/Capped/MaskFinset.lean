import Capped.Options

/- Bit masks obtained from a finite set of 21 labels. -/

namespace CappedMaskFinset
open Capped21 Witness Finset

def maskOfFinset (A : Finset (Fin 21)) : Nat :=
  Finset.fold (· ||| ·) 0 (fun x => 2 ^ x.val) A

lemma maskOfFinset_testBit {A : Finset (Fin 21)} (y : Fin 21) :
    (maskOfFinset A).testBit y.val = (y ∈ A) := by
  induction A using Finset.induction_on with
  | empty => simp [maskOfFinset]
  | @insert x A hx ih =>
    rw [maskOfFinset, Finset.fold_insert hx]
    rw [Nat.testBit_or]
    simp only [Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    have hi : (x.val = y.val ∨ (maskOfFinset A).testBit y.val = true) ↔
        (y = x ∨ y ∈ A) := by
      rw [ih]
      simp [Fin.ext_iff, eq_comm]
    simpa [maskOfFinset] using hi

lemma maskOfFinset_bit {A : Finset (Fin 21)} (y : Fin 21) :
    bit (maskOfFinset A) y.val = (y ∈ A) := by
  unfold Capped21.bit
  have hb := Witness.bit_eq (maskOfFinset A) y.val
  rw [hb]
  simp [maskOfFinset_testBit (A := A) y]

lemma maskOfFinset_lt (A : Finset (Fin 21)) : maskOfFinset A < 2^21 := by
  induction A using Finset.induction_on with
  | empty => simp [maskOfFinset]
  | @insert x A hx ih =>
    rw [maskOfFinset, Finset.fold_insert hx]
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) x.isLt
    · exact ih

private lemma foldl_count {α} (p : α → Bool) : ∀ (xs : List α) (n : Nat),
    xs.foldl (fun n x => if p x then n + 1 else n) n =
      n + (xs.map (fun x => if p x then 1 else 0)).sum := by
  intro xs
  induction xs with
  | nil => intro n; simp
  | cons x xs ih =>
    intro n
    simp only [List.foldl]
    by_cases h : p x
    · simp [h, ih, Nat.add_assoc]
    · simp [h, ih]

private lemma range_sum (f : Nat → Nat) : ∀ n,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

lemma pop21_maskOfFinset : ∀ A : Finset (Fin 21),
    Capped21.pop21 (maskOfFinset A) = A.card := by
  intro A
  have hsum (m : Nat) : pop21 m =
      ∑ i ∈ Finset.range 21, (if bit m i then 1 else 0) := by
    unfold pop21
    rw [foldl_count, range_sum]
    simp
  have hfin (m : Nat) : pop21 m =
      ∑ y : Fin 21, (if bit m y.val then 1 else 0) := by
    rw [hsum]
    symm
    have h := Fin.sum_univ_eq_sum_range (α := Nat)
      (fun i => if bit m i then 1 else 0) 21
    simpa only using h
  rw [hfin]
  rw [Finset.sum_boole]
  simp [maskOfFinset_bit]

end CappedMaskFinset
