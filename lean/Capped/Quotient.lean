import Capped.Decode
import Capped.QuotientData

namespace CappedQuotientSemantic
open CappedSemantic CappedRecipes Witness
abbrev QVertex (r : Recipe) := (Fin r.b) ⊕ Fin (z r)
def qAdj (r : Recipe) : QVertex r → QVertex r → Bool
  | Sum.inl u, Sum.inl v => baseAdj r u.val v.val
  | Sum.inl u, Sum.inr c => extraOldAdj r c u (0 : Fin 21)
  | Sum.inr c, Sum.inl u => extraOldAdj r c u (0 : Fin 21)
  | Sum.inr c, Sum.inr d => extraExtraAdj c.val d.val

theorem qAdj_swap (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (a b : QVertex r) : qAdj r a b = qAdj r b a := by
  cases a with
  | inl u =>
    cases b with
    | inl v => exact hsym u.isLt v.isLt
    | inr c => rfl
  | inr c =>
    cases b with
    | inl u => rfl
    | inr d =>
      change (c.val ^^^ d.val).beq 1 = (d.val ^^^ c.val).beq 1
      rw [Nat.xor_comm]

def qDecode (r : Recipe) (i : Nat) : QVertex r :=
  if _h : i < r.b then Sum.inl (mkFin r.b i r.hb)
  else Sum.inr (mkFin (z r) (i-r.b) r.hz)

def qRow (r : Recipe) (i : Nat) : Nat :=
  (List.range i).foldl (fun m j => if qAdj r (qDecode r j) (qDecode r i) then m ||| 2^j else m) 0

def qRowsAgreement (r : Recipe) (rows : List Nat) : Bool :=
  (List.range (r.b + z r)).all (fun i =>
    (row rows i &&& (2^i - 1)) = qRow r i)

def qAdjAgreement (r : Recipe) : Bool :=
  (List.range (r.b + z r)).all (fun i =>
    (List.range i).all (fun j =>
      (qRow r i).testBit j == (qAdj r (qDecode r j) (qDecode r i))))

theorem qAdjAgreement_eq_true (r : Recipe) : qAdjAgreement r = true := by
  refine List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j hj => ?_
  exact beq_iff_eq.mpr (CappedDecodeBridge.fold_bit
    (fun k => qAdj r (qDecode r k) (qDecode r i)) i j (List.mem_range.mp hj))

open CappedQData16 CappedQData17 CappedQData18 CappedQData20 CappedQData21

def q16_ok : Bool := qRowsAgreement r8_16 CappedQData16.qRows

def q17_ok : Bool := qRowsAgreement r8_17 CappedQData17.qRows_r8_17

def q18_ok : Bool := qRowsAgreement r8_18 CappedQData18.qRows_r8_18

def q20_ok : Bool := qRowsAgreement r8_20 CappedQData20.qRows_r8_20

def q21_ok : Bool := qRowsAgreement r8_21 CappedQData21.qRows_r8_21

theorem q16_agreement : q16_ok = true := by decide +kernel
theorem q17_agreement : q17_ok = true := by decide +kernel
theorem q18_agreement : q18_ok = true := by decide +kernel
theorem q20_agreement : q20_ok = true := by decide +kernel
theorem q21_agreement : q21_ok = true := by decide +kernel

theorem qAdj_of_qRow {r : Recipe} (ha : qAdjAgreement r = true)
    {i j : Nat} (hi : i < r.b + z r) (hj : j < i) :
    (qRow r i).testBit j = (qAdj r (qDecode r j) (qDecode r i)) := by
  have hi' := (List.all_eq_true.mp ha) i (by simp [List.mem_range, hi])
  have hj' := (List.all_eq_true.mp hi') j (by simp [List.mem_range, hj])
  exact of_decide_eq_true hj'

def qRowGraph (r : Recipe) : SimpleGraph (Fin (r.b + z r)) where
  Adj i j := i ≠ j ∧ (qRow r (max i.val j.val)).testBit (min i.val j.val) = true
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by simpa [max_comm, min_comm] using h.2⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

def qSemanticGraphFin (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u) :
    SimpleGraph (Fin (r.b + z r)) where
  Adj i j := i ≠ j ∧ qAdj r (qDecode r i.val) (qDecode r j.val) = true
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by
      rw [qAdj_swap r hsym]
      exact h.2⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

theorem rowGraph_eq_qRowGraph {r : Recipe} {rows : List Nat}
    (h : qRowsAgreement r rows = true) :
    rowGraph (r.b + z r) rows = qRowGraph r := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rowGraph]
  have hi := (List.all_eq_true.mp h) (max i.val j.val) (by
    simp [List.mem_range]
    )
  have heq : row rows (max i.val j.val) &&& (2^(max i.val j.val) - 1) =
      qRow r (max i.val j.val) := of_decide_eq_true hi
  have hval : i.val ≠ j.val := by
    intro e
    apply hij
    exact Fin.ext e
  have hj : min i.val j.val < max i.val j.val := by omega
  have hmask : (row rows (max i.val j.val)).testBit (min i.val j.val) =
      (qRow r (max i.val j.val)).testBit (min i.val j.val) := by
    have hb := congrArg (fun x : Nat => x.testBit (min i.val j.val)) heq
    rw [Nat.testBit_and] at hb
    have hm : (2^(max i.val j.val) - 1).testBit (min i.val j.val) = true := by
      simp [Nat.testBit_two_pow_sub_one, hj]
    simpa [hm] using hb
  simp [rowGraph, qRowGraph, hmask]

theorem qRowGraph_eq_qSemanticGraphFin {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (ha : qAdjAgreement r = true) :
    qRowGraph r = qSemanticGraphFin r hsym := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [qRowGraph, qSemanticGraphFin]
  have hlt : min i.val j.val < max i.val j.val := by omega
  have hq := qAdj_of_qRow ha (by omega) hlt
  have hq' : (qRow r (max i.val j.val)).testBit (min i.val j.val) =
      (qAdj r (qDecode r i.val) (qDecode r j.val)) := by
    by_cases hltij : i.val < j.val
    · simpa [min_eq_left hltij.le, max_eq_right hltij.le] using hq
    · have hltji : j.val < i.val := by omega
      have hs := qAdj_swap r hsym (qDecode r j.val) (qDecode r i.val)
      simpa [min_eq_right hltji.le, max_eq_left hltji.le, hs] using hq
  simp [qRowGraph, qSemanticGraphFin, hq']

theorem q16_graph_eq_semantic :
    rowGraph (r8_16.b + z r8_16) CappedQData16.qRows =
      qRowGraph r8_16 := rowGraph_eq_qRowGraph q16_agreement

theorem q17_graph_eq_semantic :
    rowGraph (r8_17.b + z r8_17) CappedQData17.qRows_r8_17 =
      qRowGraph r8_17 := rowGraph_eq_qRowGraph q17_agreement

theorem q18_graph_eq_semantic :
    rowGraph (r8_18.b + z r8_18) CappedQData18.qRows_r8_18 =
      qRowGraph r8_18 := rowGraph_eq_qRowGraph q18_agreement

theorem q20_graph_eq_semantic :
    rowGraph (r8_20.b + z r8_20) CappedQData20.qRows_r8_20 =
      qRowGraph r8_20 := rowGraph_eq_qRowGraph q20_agreement

theorem q21_graph_eq_semantic :
    rowGraph (r8_21.b + z r8_21) CappedQData21.qRows_r8_21 =
      qRowGraph r8_21 := rowGraph_eq_qRowGraph q21_agreement
end CappedQuotientSemantic
