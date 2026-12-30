import Capped.Options
import Capped.Graph

/- Finite facts about the 21-label option table used by the semantic proof. -/

namespace Capped21
open CappedSemantic

lemma options_complete_mem {used : Nat} (hu : used < 2^21)
    (hv : validOption used = true) :
    (used, optionBan used) ∈ options := by
  have hu' : used < 2097152 := by simpa using hu
  have hall := List.all_eq_true.mp options_complete_proof used (by
    simp [List.mem_range, hu'])
  have heq : (validOption used ==
      options.any (fun p => p.1 == used)) = true := of_decide_eq_true hall
  have hany : options.any (fun p => p.1 == used) = true := by
    simpa [hv] using heq
  obtain ⟨p, hp, hpu⟩ := List.any_eq_true.mp hany
  have hpeq : p.1 = used := by
    simpa using (of_decide_eq_true hpu)
  have hopt := options_ok_proof
  simp only [options_ok, Bool.and_eq_true] at hopt
  have hentry := List.all_eq_true.mp hopt.1 p hp
  have he : validOption p.1 = true ∧ (optionBan p.1 == p.2) = true := by
    simpa [Bool.and_eq_true] using hentry
  have hb : optionBan p.1 = p.2 := by simpa using he.2
  have hp' : p.1 = used := hpeq
  have hp'' : p.2 = optionBan used := by
    rw [← hp']
    exact hb.symm
  have heqpair : (used, optionBan used) = p := by
    exact Prod.ext hp'.symm hp''.symm
  rw [heqpair]
  exact hp

/-- A mask obtained by setting only bits absent from `v` is disjoint from `v`. -/
private lemma fold_disjoint (p : Nat → Bool) (v n : Nat)
    (h : ∀ j < n, bit v j = true → p j ≠ true) :
    ((List.range n).foldl (fun m j => if p j then m ||| (2^j) else m) 0) &&& v = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [List.range_succ, List.foldl_append]
    by_cases hp : p n = true
    · have hv : v.testBit n = false := by
        by_contra! hv
        exact h n (Nat.lt_succ_self n) (by simp [bit, Witness.bit_eq, hv]) hp
      simp [hp, Nat.and_or_distrib_right, hprev, Nat.two_pow_and, hv]
    · simp [hp, hprev]

def unitFree (used : Nat) : Bool :=
  (List.range 21).all (fun i =>
    (List.range 21).all (fun j =>
      if bit used i && bit used j then !unitAdj i j else true))

lemma validOption_of_unitFree {used : Nat} (_hu : used < 2^21)
    (hf : unitFree used = true) : validOption used = true := by
  apply List.all_eq_true.mpr
  intro i hi
  split
  next hbit =>
    apply beq_iff_eq.mpr
    unfold insideMask
    apply fold_disjoint
    intro j hj hbj hp
    have hij := List.all_eq_true.mp (List.all_eq_true.mp hf i hi) j (List.mem_range.mpr hj)
    have hadj : unitAdj i j = true := by
      simp [unitAdj, List.mem_range] at hi hp ⊢
      omega
    simp [hbit, hbj, hadj] at hij
  next => rfl

lemma option_cross_safe {u v : Nat} (_hu : (u, optionBan u) ∈ options)
    (_hv : (v, optionBan v) ∈ options)
    (hfree : (List.range 21).all (fun i =>
      (List.range 21).all (fun j =>
        if bit u i && bit v j then !crossAdj i j else true)) = true) :
    (List.range 21).all (fun i =>
      if bit u i then (outgoingMask i &&& v) == 0 else true) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  split
  next hbit =>
    apply beq_iff_eq.mpr
    unfold outgoingMask
    apply fold_disjoint
    intro j hj hbj hp
    have hij := List.all_eq_true.mp (List.all_eq_true.mp hfree i hi) j (List.mem_range.mpr hj)
    have hadj : crossAdj i j = true := by
      simpa [crossAdj, Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 21)] using hp
    simp [hbit, hbj, hadj] at hij
  next => rfl

end Capped21
