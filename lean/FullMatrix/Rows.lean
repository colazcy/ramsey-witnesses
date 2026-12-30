import Capped.Matrix

/-! Check every bit of a full adjacency matrix, including the diagonal.
Each old vertex has a row of complete 21-bit blocks followed by a short
mask for its extra neighbours. Extra vertices use the same untruncated
rows as the lower-triangle checker. -/

namespace CappedFullMatrix
open CappedSemantic CappedRowsBridge Witness SimpleGraph
open CappedDecodeBridge CappedKernelMatrix

def Represents {n : Nat} (G : SimpleGraph (Fin n)) (rows : List Nat) : Prop :=
  rows.length = n ∧ ∀ i j : Fin n, (row rows i.val).testBit j.val = true ↔ G.Adj i j

private def transposeMask (y : Nat) : Nat :=
  27997472141142161056437613376766821301588398087508253697414175499299290799666427146944353162043671318162006465822636768764301955272
    >>> (21 * y)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem transpose_bit : ∀ x y : Fin 21,
    (transposeMask y.val).testBit x.val = crossAdj y.val x.val := by
  decide +kernel

private def block (r : Recipe) (v y u : Nat) : Nat :=
  if u = v then unitMask y
  else if baseAdj r u v then 2 ^ 21 - 1
  else if u < v then crossMask y else transposeMask y

private theorem block_bit (r : Recipe) (u v : Fin r.b) (x y : Fin 21) :
    (block r v.val y.val u.val).testBit x.val = oldAdj r u x v y := by
  unfold block oldAdj
  split
  · exact (templates x y).1
  split
  · exact (Nat.testBit_two_pow_sub_one 21 _).trans (decide_eq_true x.isLt)
  split
  · exact (templates x y).2
  · exact transpose_bit x y

private def extraMask (r : Recipe) (v : Nat) : Nat :=
  (List.range (z r)).foldl (fun m c =>
    let centre := r.centres[c]!
    if v = centre || baseAdj r v centre then m ||| (2 ^ c) else m) 0

private theorem extraMask_bit (r : Recipe) (v : Fin r.b) (y : Fin 21) (c : Fin (z r)) :
    (extraMask r v.val).testBit c.val = extraOldAdj r c v y := by
  exact fold_bit (fun d => v.val = r.centres[d]! || baseAdj r v.val r.centres[d]!)
    (z r) c.val c.isLt

private def fullRow (r : Recipe) (i : Nat) : Nat :=
  if i < 21 * r.b then
    joinBlocks r.b (block r (i / 21) (i % 21)) (extraMask r (i / 21))
  else
    extraRow r (i - 21 * r.b) % 2 ^ n r

private theorem fullRow_bit {r : Recipe} {i j : Nat} (hi : i < n r) (hj : j < n r) :
    (fullRow r i).testBit j = adj r (decode r j) (decode r i) := by
  unfold fullRow
  split
  next h =>
    rw [decode_old h]
    by_cases h' : j < 21 * r.b
    · rw [decode_old h', bit_before h']
      exact block_bit r ⟨j / 21, by omega⟩ ⟨i / 21, by omega⟩
        ⟨j % 21, by omega⟩ ⟨i % 21, by omega⟩
    · rw [decode_extra h' hj, bit_after h']
      exact extraMask_bit r ⟨i / 21, by omega⟩ ⟨i % 21, by omega⟩
        ⟨j - 21 * r.b, by unfold n at hj; omega⟩
  next h =>
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    exact extraRow_bit h hi hj

private def checkFrom (r : Recipe) (rows : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun i => i.beq (n r))
    (fun m _ rest i => (fullRow r i).beq m && rest (i + 1)) rows) start

private theorem checkFrom_spec {r : Recipe} {rows : List Nat} {start : Nat}
    (h : checkFrom r rows start = true) :
    start + rows.length = n r ∧ ∀ i < rows.length, row rows i = fullRow r (start + i) := by
  induction rows generalizing start with
  | nil => exact ⟨Nat.eq_of_beq_eq_true h, by simp⟩
  | cons m rows ih =>
    change ((fullRow r start).beq m && checkFrom r rows (start + 1)) = true at h
    obtain ⟨hm, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hlen, htail⟩ := ih hr
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro i hi
    cases i with
    | zero => exact (Nat.eq_of_beq_eq_true hm).symm
    | succ i =>
      rw [show start + (i + 1) = start + 1 + i by omega]
      exact htail i (by simpa using hi)

def fullCheck (r : Recipe) (rows : List Nat) : Bool := checkFrom r rows 0

theorem fullCheck_sound {r : Recipe} {rows : List Nat} (h : fullCheck r rows = true) :
    Represents (semanticGraphFin r) rows := by
  obtain ⟨hlen, hrows⟩ := checkFrom_spec h
  simp only [Nat.zero_add] at hlen hrows
  refine ⟨hlen, ?_⟩
  intro i j
  have hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u :=
    fun {u v} _ _ => CappedBaseChecks.base_symmetric r u v
  rw [hrows i.val (hlen.symm ▸ i.isLt), fullRow_bit i.isLt j.isLt,
    adj_swap r hsym, semanticGraphFin_eq_comap r hsym]
  rfl

end CappedFullMatrix
