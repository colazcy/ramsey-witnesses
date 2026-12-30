import Capped.Decode

/-! Compute the lower triangle one block at a time. Each row contains a
prefix of complete blocks, followed by one partial block. For old vertices
the partial block is a row of the unit graph. For the extra vertices it is
a row of the matching given by xor with 1. -/

namespace CappedKernelMatrix
open CappedSemantic CappedDecodeBridge Witness

/-! Both templates store bit (21 * y + x) for the edge from x to y.
The finite proof below verifies all bits used in the computation. -/

def unitMask (y : Nat) : Nat :=
  2411257918982825046830891819723155311297422964518283136870871663897851937832469758685199167600291400582508703068143108426254694165814
    >>> (21 * y)

def crossMask (y : Nat) : Nat :=
  422312353472887865342275491261138513412079209047261763578472646679568989055218234381385903116860789287161558600955242945661827859072
    >>> (21 * y)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem templates : ∀ x y : Fin 21,
    (unitMask y.val).testBit x.val = unitAdj x.val y.val ∧
    (crossMask y.val).testBit x.val = crossAdj x.val y.val := by
  decide +kernel

private def pack (k : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun u prev => prev ||| ((f u % 2 ^ 21) <<< (21 * u))) k

private theorem pack_bit (k : Nat) (f : Nat → Nat) (j : Nat) :
    (pack k f).testBit j =
      (decide (j < 21 * k) && (f (j / 21)).testBit (j % 21)) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    change (pack k f ||| ((f k % 2 ^ 21) <<< (21 * k))).testBit j = _
    rw [Nat.testBit_lor, ih, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    by_cases hj : j < 21 * k
    · simp [hj, show ¬ j ≥ 21 * k by omega, show j < 21 * (k+1) by omega]
    by_cases hk : j < 21 * (k+1)
    · simp [hj, hk, show j ≥ 21 * k by omega, show j - 21 * k < 21 by omega,
        show j / 21 = k by omega, show j % 21 = j - 21 * k by omega]
    · simp [hj, hk, show ¬ j - 21 * k < 21 by omega]

def joinBlocks (k : Nat) (f : Nat → Nat) (last : Nat) : Nat :=
  pack k f ||| (last <<< (21 * k))

theorem bit_before {j k : Nat} (h : j < 21 * k) (f : Nat → Nat) (last : Nat) :
    (joinBlocks k f last).testBit j = (f (j / 21)).testBit (j % 21) := by
  simp [joinBlocks, pack_bit, Nat.testBit_shiftLeft, h,
    show ¬ j ≥ 21 * k by omega]

theorem bit_after {j k : Nat} (h : ¬ j < 21 * k) (f : Nat → Nat) (last : Nat) :
    (joinBlocks k f last).testBit j = last.testBit (j - 21 * k) := by
  simp [joinBlocks, pack_bit, Nat.testBit_shiftLeft, h,
    show j ≥ 21 * k by omega]

private def oldRow (r : Recipe) (v y : Nat) : Nat :=
  joinBlocks v (fun u =>
    cond (bit (row r.baseRows v) u) (2 ^ 21 - 1) (crossMask y)) (unitMask y)

def extraRow (r : Recipe) (d : Nat) : Nat :=
  let centre := r.centres[d]!
  joinBlocks r.b (fun u =>
    cond (u = centre || baseAdj r u centre) (2 ^ 21 - 1) 0) (2 ^ (1 ^^^ d))

private def packedRow (r : Recipe) (i : Nat) : Nat :=
  (cond (i.blt (21 * r.b)) (oldRow r (i / 21) (i % 21)) (extraRow r (i - 21 * r.b)))
    % (2 ^ i)

theorem decode_old {r : Recipe} {i : Nat} (hi : i < 21 * r.b) :
    decode r i = .inl (⟨i / 21, by omega⟩, ⟨i % 21, by omega⟩) := by
  simp [decode, hi, mkFin, Nat.mod_eq_of_lt (show i / 21 < r.b by omega)]

theorem decode_extra {r : Recipe} {i : Nat} (hi : ¬ i < 21 * r.b)
    (hn : i < n r) :
    decode r i = .inr ⟨i - 21 * r.b, by unfold n at hn; omega⟩ := by
  unfold n at hn
  simp [decode, hi, mkFin, Nat.mod_eq_of_lt (show i - 21 * r.b < z r by omega)]

private theorem matching (c d : Nat) :
    (2 ^ (1 ^^^ d)).testBit c = extraExtraAdj c d := by
  rw [Nat.testBit_two_pow, extraExtraAdj, Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq]
  constructor
  · rintro rfl
    simp
  · intro h
    rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- A cap vertex sees precisely its centre's closed neighbourhood
and its matching partner, if that partner exists. -/
theorem extraRow_bit {r : Recipe} {i j : Nat}
    (hi : ¬ i < 21 * r.b) (hn : i < n r) (hj : j < n r) :
    (extraRow r (i - 21 * r.b)).testBit j = adj r (decode r j) (decode r i) := by
  rw [decode_extra hi hn]
  unfold extraRow
  by_cases h : j < 21 * r.b
  · rw [decode_old h, bit_before h]
    have hfull : Nat.testBit 2097151 (j % 21) = true :=
      (Nat.testBit_two_pow_sub_one 21 _).trans (decide_eq_true (by omega))
    simp only [adj, extraOldAdj]
    cases (decide (j / 21 = r.centres[i - 21 * r.b]!) ||
      baseAdj r (j / 21) r.centres[i - 21 * r.b]!) <;> simp [hfull]
  · rw [decode_extra h hj, bit_after h]
    exact matching _ _

private theorem packedRow_bit {r : Recipe} {i j : Nat} (hn : i < n r) (hj : j < i) :
    (packedRow r i).testBit j = adj r (decode r j) (decode r i) := by
  unfold packedRow
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  have hmod : j % 21 < 21 := by omega
  have hfull : Nat.testBit 2097151 (j % 21) = true :=
    (Nat.testBit_two_pow_sub_one 21 _).trans (decide_eq_true hmod)
  by_cases hi : i < 21 * r.b
  · rw [show i.blt (21 * r.b) = true from Nat.blt_eq.mpr hi, Bool.cond_true,
      decode_old hi, decode_old (lt_trans hj hi)]
    simp only [oldRow, adj, oldAdj]
    have ht := templates ⟨j % 21, hmod⟩ ⟨i % 21, by omega⟩
    by_cases h : j < 21 * (i / 21)
    · rw [bit_before h]
      have huv : j / 21 < i / 21 := by omega
      simp only [baseAdj, ite_eq_right huv.ne, ite_eq_left huv]
      cases bit (row r.baseRows (i / 21)) (j / 21) <;>
        simp [hfull, ht.2]
    · rw [bit_after h, show j - 21 * (i / 21) = j % 21 by omega,
        ite_eq_left (show j / 21 = i / 21 by omega)]
      exact ht.1
  · have hblt : i.blt (21 * r.b) = false := by simp [← Bool.not_eq_true, Nat.blt_eq, hi]
    rw [hblt, Bool.cond_false]
    exact extraRow_bit hi hn (lt_trans hj hn)

private theorem semanticRow_high (r : Recipe) (i j : Nat) (h : i ≤ j) :
    (semanticRow r i).testBit j = false := by
  let p := fun k => adj r (decode r k) (decode r i)
  suffices ∀ m ≤ j,
      ((List.range m).foldl (fun a k => if p k then a ||| (2 ^ k) else a) 0).testBit j =
        false from this i h
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    cases hp : p m <;>
      simp [List.range_succ, List.foldl_append, hp,
        ih (by omega), show m ≠ j by omega]

private theorem packedRow_eq (r : Recipe) {i : Nat} (hi : i < n r) :
    packedRow r i = semanticRow r i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < i
  · exact (packedRow_bit hi hj).trans (semanticRow_bit r hj).symm
  · rw [semanticRow_high r i j (by omega), packedRow, Nat.testBit_mod_two_pow]
    simp [hj]

/-! Traverse the supplied row list once. Checking the final index also
ensures that the list has exactly the required length. -/

def checkRows (r : Recipe) (rows : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun i => i.beq (n r))
    (fun m _ rest i => (packedRow r i).beq m && rest (i + 1)) rows) start

private theorem checkRows_spec {r : Recipe} {rows : List Nat} {start : Nat}
    (h : checkRows r rows start = true) :
    start + rows.length = n r ∧
      (List.range' start rows.length).map (semanticRow r) = rows := by
  induction rows generalizing start with
  | nil => exact ⟨Nat.eq_of_beq_eq_true h, rfl⟩
  | cons m rows ih =>
    change ((packedRow r start).beq m && checkRows r rows (start + 1)) = true at h
    obtain ⟨hm, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hlen, htail⟩ := ih hr
    have heq := Nat.eq_of_beq_eq_true hm
    rw [packedRow_eq r (by omega)] at heq
    rw [List.length_cons, List.range'_succ, List.map_cons, heq, htail]
    exact ⟨by omega, rfl⟩

theorem checkRows_sound {r : Recipe} {rows : List Nat}
    (h : checkRows r rows 0 = true) : semanticRows r = rows := by
  obtain ⟨hlen, hrows⟩ := checkRows_spec h
  rw [Nat.zero_add] at hlen
  rw [semanticRows, List.range_eq_range', ← hlen, hrows]

end CappedKernelMatrix
