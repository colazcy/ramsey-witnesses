import Capped.MaskFinset
import Capped.OptionLemmas

/-! Counting independent subsets of one block via the certified option table. -/

namespace Capped21
open CappedSemantic CappedMaskFinset

set_option maxRecDepth 10000 in
theorem option_masks_nodup : (options.map Prod.fst).Nodup := by
  have h : (options.map Prod.fst).IsChain (· < ·) := by decide +kernel
  exact h.pairwise.nodup

set_option maxRecDepth 10000 in
private theorem option_masks_bounded :
    options.all (fun p => p.1 < 2^21) = true := by decide +kernel

private theorem insideMask_of_unitAdj :
    ∀ i j : Fin 21, unitAdj i j = true → (insideMask i).testBit j = true := by
  decide +kernel

private theorem mask_injective : Function.Injective maskOfFinset := by
  intro S T h
  ext x
  rw [← maskOfFinset_bit, ← maskOfFinset_bit, h]

private theorem exists_labels {u : Nat} (hu : u < 2^21) :
    ∃ S : Finset (Fin 21), maskOfFinset S = u := by
  let S := Finset.univ.filter (fun x : Fin 21 => u.testBit x)
  refine ⟨S, Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i < 21
  · rw [Bool.eq_iff_iff]
    change (maskOfFinset S).testBit (⟨i, hi⟩ : Fin 21).val = true ↔ _
    rw [maskOfFinset_testBit]
    simp [S]
  · have hpow : 2^21 ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((maskOfFinset_lt S).trans_le hpow),
      Nat.testBit_lt_two_pow (hu.trans_le hpow)]

private theorem valid_mask_iff (S : Finset (Fin 21)) :
    validOption (maskOfFinset S) = true ↔
      ∀ x ∈ S, ∀ y ∈ S, unitAdj x y = false := by
  constructor
  · intro hv x hx y hy
    have h := List.all_eq_true.mp hv x.val (List.mem_range.mpr x.isLt)
    simp only [maskOfFinset_bit, hx, ite_true, beq_iff_eq] at h
    have hz := congrArg (fun m : Nat => m.testBit y.val) h
    cases hxy : unitAdj x y with
    | false => rfl
    | true =>
      have hbit := (maskOfFinset_testBit (A := S) y).mpr hy
      simp [Nat.testBit_and, insideMask_of_unitAdj x y hxy, hbit] at hz
  · intro h
    apply validOption_of_unitFree (maskOfFinset_lt S)
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    let x : Fin 21 := ⟨i, List.mem_range.mp hi⟩
    let y : Fin 21 := ⟨j, List.mem_range.mp hj⟩
    split
    next hbits =>
      rw [Bool.and_eq_true] at hbits
      have hxy := h x ((maskOfFinset_bit x).mp hbits.1) y ((maskOfFinset_bit y).mp hbits.2)
      change (!unitAdj x y) = true
      simp [hxy]
    · rfl

/-- The option masks are exactly the images of the independent label sets. -/
theorem independent_block_masks :
    (Finset.univ.filter (fun S : Finset (Fin 21) =>
      ∀ x ∈ S, ∀ y ∈ S, unitAdj x y = false)).image maskOfFinset =
        (options.map Prod.fst).toFinset := by
  ext u
  rw [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hv := (valid_mask_iff S).mpr (Finset.mem_filter.mp hS).2
    exact ⟨_, options_complete_mem (maskOfFinset_lt S) hv, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hu := of_decide_eq_true (List.all_eq_true.mp option_masks_bounded p hp)
    obtain ⟨S, hS⟩ := exists_labels hu
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (valid_mask_iff S).mp ?_⟩, hS⟩
    rw [hS]
    have hok := options_ok_proof
    rw [options_ok, Bool.and_eq_true] at hok
    have hentry := List.all_eq_true.mp hok.1 p hp
    rw [Bool.and_eq_true] at hentry
    exact hentry.1

/-- A 21-label block has 410 independent subsets, including the empty set. -/
theorem independent_block_count :
    (Finset.univ.filter (fun S : Finset (Fin 21) =>
      ∀ x ∈ S, ∀ y ∈ S, unitAdj x y = false)).card = 410 := by
  rw [← Finset.card_image_of_injective _ mask_injective, independent_block_masks,
    List.toFinset_card_of_nodup option_masks_nodup, List.length_map]
  have hok := options_ok_proof
  rw [options_ok, Bool.and_eq_true] at hok
  exact eq_of_beq hok.2

end Capped21
