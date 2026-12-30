import Capped.Rules

/-!
# A criterion for ordinary finite simple graphs

This statement takes a graph, an indexing of its centres and a second
graph satisfying the four clauses of `Rules`. No encoding or certificate
is part of its hypotheses. The encoding needed by the kernel proofs is
constructed here from the given graph.
-/
namespace CappedPaper
open SimpleGraph CappedKernelRed CappedRowsBridge CappedDecodeBridge CappedTheory Witness

variable {b z : Nat}

/-- The twelve words of the table in the proof notes, in the same order. -/
def word (k : Fin 12) : Fin 8 → Fin 21 := labelAt k

/-- A forbidden configuration only requires edges where the corresponding
directed difference fails. Extra edges do not prevent an embedding. -/
def Avoids (B : SimpleGraph (Fin b)) : Prop :=
  ∀ k : Fin 12, ∀ u : Fin 8 → Fin b, StrictMono u →
    (∀ i j : Fin 8, i < j → diff (word k i) (word k j) ∉ D → B.Adj (u i) (u j)) → False

private theorem difference_fails (k : Fin 12) (i j : Fin 8) (h : i < j) :
    patterns[k.val].testBit (8 * i.val + j.val) = true ↔
    diff (word k i) (word k j) ∉ D := by
  rw [labels_spec k i j h, ← between_spec]
  simp [word]

private theorem avoids_iff (r : CappedSemantic.Recipe) :
    NoPatterns r ↔ Avoids (rowGraph r.b r.baseRows) := by
  constructor
  · intro h k u ho he
    apply h patterns[k.val] (List.getElem_mem _) u ho
    intro i j hij ht
    exact (base_edge _ _ _).mp (he i j hij ((difference_fails k i j hij).mp ht))
  · intro h p hp u ho he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    let l : Fin 12 := ⟨k, hk⟩
    apply h l u ho
    intro i j hij ht
    exact (base_edge _ _ _).mpr (he i j hij ((difference_fails l i j hij).mpr ht))

private theorem triangle_iff (r : CappedSemantic.Recipe) :
    TriangleFree r ↔ (rowGraph r.b r.baseRows).CliqueFree 3 := by
  constructor
  · intro h s hs
    obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
    exact h u v w ((base_edge r _ _).mp huv) ((base_edge r _ _).mp hvw)
      ((base_edge r _ _).mp huw)
  · intro h u v w huv hvw huw
    exact h {u, v, w} (is3Clique_triple_iff.mpr
      ⟨(base_edge r _ _).mpr huv, (base_edge r _ _).mpr huw, (base_edge r _ _).mpr hvw⟩)

open scoped Classical in
private noncomputable def edge (B : SimpleGraph (Fin b)) (i j : Nat) : Bool :=
  if h : i < b then
    if k : j < b then decide (B.Adj ⟨i, h⟩ ⟨j, k⟩) else false
  else false

private noncomputable def entries (B : SimpleGraph (Fin b)) (i : Nat) : Nat :=
  (List.range i).foldl (fun m j => if edge B i j then m ||| (2 ^ j) else m) 0

private noncomputable def recipe (hz : 0 < z) (B : SimpleGraph (Fin b)) (c : Fin z → Fin b) :
    CappedSemantic.Recipe where
  b := b
  t := z + 6
  baseRows := (List.range b).map (entries B)
  centres := List.ofFn (fun i => (c i).val)
  hb := Nat.zero_lt_of_lt (c ⟨0, hz⟩).isLt
  hz := hz
  hbase := by simp
  hcentres := by simp
  hcentresBound := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact decide_eq_true (c i).isLt

private theorem base_eq (hz : 0 < z) (B : SimpleGraph (Fin b)) (c : Fin z → Fin b) :
    rowGraph b (recipe hz B c).baseRows = B := by
  let H := rowGraph b (recipe hz B c).baseRows
  have lower (i j : Fin b) (h : j < i) : H.Adj i j ↔ B.Adj i j := by
    have hv : j.val < i.val := h
    change (i ≠ j ∧ (row ((List.range b).map (entries B)) (max i.val j.val)).testBit
        (min i.val j.val) = true) ↔ _
    rw [max_eq_left hv.le, min_eq_right hv.le, row_map_range _ b i.val i.isLt, entries,
      fold_bit _ i.val j.val hv]
    simp [h.ne', edge, i.isLt, j.isLt]
  change H = B
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [adj_comm, lower j i h, adj_comm]
  · simp
  · exact lower i j h

private theorem centres_eq (hz : 0 < z) (B : SimpleGraph (Fin b)) (c : Fin z → Fin b) :
    centre (recipe hz B c) = c := by
  funext i
  apply Fin.ext
  change (List.ofFn (fun j => (c j).val))[i.val]! = (c i).val
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  rfl

private theorem canonical (hz : 0 < z) (B : SimpleGraph (Fin b)) (c : Fin z → Fin b) :
    Rules B c (semanticGraphFin (recipe hz B c)) := by
  have h := from_recipe (recipe hz B c)
  erw [base_eq hz B c, centres_eq hz B c] at h
  exact h

/-- Existence and uniqueness do not require the centres to be independent. -/
theorem exists_unique (hz : 0 < z) (B : SimpleGraph (Fin b)) (c : Fin z → Fin b) :
    ∃! G, Rules B c G :=
  ⟨_, canonical hz B c, fun _ h => h.unique (canonical hz B c)⟩

variable {B : SimpleGraph (Fin b)} {c : Fin z → Fin b} {G : SimpleGraph (Fin (21 * b + z))}

private theorem independent (hz : 0 < z) (hc : Function.Injective c)
    (hi : B.IsIndepSet (Set.range c)) : CentresIndependent (recipe hz B c) := by
  let r := recipe hz B c
  have he : centre r = c := centres_eq hz B c
  intro i j h
  have hne := hc.ne (show (i : Fin z) ≠ j from h)
  change (centre r i).val ≠ (centre r j).val ∧
    CappedSemantic.baseAdj r (centre r i).val (centre r j).val = false
  constructor
  · erw [he]
    exact fun h => hne (Fin.ext h)
  · apply Bool.eq_false_iff.mpr
    intro hadj
    have hedge := (base_edge r (centre r i) (centre r j)).mpr hadj
    erw [base_eq hz B c, he] at hedge
    exact hi (Set.mem_range_self i) (Set.mem_range_self j) hne hedge

/-- The theorem on page 1 of the proof notes, using only the two graphs,
their vertex counts, the centres and the twelve displayed label sequences. -/
theorem criterion (hz : 0 < z) (hc : Function.Injective c) (hi : B.IsIndepSet (Set.range c))
    (g : Rules B c G) :
    (G.cliqueNum < 8 ∧ G.indepNum < z + 6) ↔
      10 ≤ z ∧ B.CliqueFree 3 ∧ Avoids B ∧ B.indepNum = z := by
  have h := CappedTheory.criterion (recipe hz B c) (independent hz hc hi)
  rw [free_iff, free_iff, cliqueNum_compl, triangle_iff, avoids_iff] at h
  erw [base_eq hz B c] at h
  rw [g.unique (canonical hz B c)]
  exact h

theorem independence (hc : Function.Injective c) (hi : B.IsIndepSet (Set.range c))
    (g : Rules B c G) (h : 10 ≤ z) : G.indepNum = B.indepNum + 5 := by
  have hz : 0 < z := by omega
  have e := CappedTheory.independence (recipe hz B c) (independent hz hc hi) h
  erw [base_eq hz B c] at e
  rw [g.unique (canonical hz B c)]
  exact e

/-- For a maximum independent set of centres, the cutoff is exact on
both sides, including the single-centre case. -/
theorem independence_of_maximum (hz : 0 < z) (hc : Function.Injective c)
    (hi : B.IsIndepSet (Set.range c)) (g : Rules B c G) (ha : B.indepNum = z) :
    G.indepNum = z + (if 10 ≤ z then 5 else 6) := by
  have hbase : (rowGraph b (recipe hz B c).baseRows).indepNum = z := by
    rw [base_eq hz B c, ha]
  rw [g.unique (canonical hz B c)]
  exact CappedTheory.independence_of_maximum (recipe hz B c) (independent hz hc hi) hbase

/-- A lower bound from the base graph alone, with no search certificate as a premise. -/
theorem lower_bound (hc : Function.Injective c) (hi : B.IsIndepSet (Set.range c)) (hz : 10 ≤ z)
    (ht : B.CliqueFree 3) (hp : Avoids B) (ha : B.indepNum = z) :
    21 * b + z + 1 ≤ ramsey 8 (z + 6) := by
  have hz' : 0 < z := by omega
  obtain ⟨G, g, _⟩ := exists_unique hz' B c
  have h := (criterion hz' hc hi g).mpr ⟨hz, ht, hp, ha⟩
  rw [← free_iff, ← cliqueNum_compl, ← free_iff] at h
  exact lt_ramsey fun bad => (bad G).elim (fun e => e h.1) (fun e => e h.2)

end CappedPaper
