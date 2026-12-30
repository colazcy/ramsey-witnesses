import Capped.Chain
import Capped.ChainExtraction
import Capped.ExtraBounds
import Capped.RedDefs

/-! Project independent sets in the quotient to independent sets in the base.
Each extra vertex is sent to its centre. The closed neighbourhood condition
prevents an occupied block from colliding with an extra vertex. -/

namespace CappedTheory
open CappedSemantic CappedKernelRed Witness CappedQuotientSemantic
  CappedQuotientProjection CappedChainExtraction CappedExtraBounds SimpleGraph Finset

def centre (r : Recipe) (c : Fin (z r)) : Fin r.b :=
  ⟨r.centres[c.val]!, by
    have hc : c.val < r.centres.length := by rw [r.hcentres]; exact c.isLt
    rw [getElem!_pos r.centres c.val hc]
    exact of_decide_eq_true (List.all_eq_true.mp r.hcentresBound _ (List.getElem_mem hc))⟩

theorem base_edge (r : Recipe) (u v : Fin r.b) :
    (rowGraph r.b r.baseRows).Adj u v ↔ baseAdj r u.val v.val = true := by
  have hb (m i : Nat) : bit m i = true ↔ m.testBit i = true := by
    simp [bit, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy u.val v.val with h | h | h
  · simp [rowGraph, baseAdj, Fin.ext_iff, h, h.ne, hb, max_eq_right h.le, min_eq_left h.le]
  · simp [rowGraph, baseAdj, Fin.ext_iff, h]
  · simp [rowGraph, baseAdj, Fin.ext_iff, h.not_gt, h.ne', hb, max_eq_left h.le, min_eq_right h.le]

private theorem card_le_base {r : Recipe} {V : Type} (S : Finset V) (f : V → Fin r.b)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (f i).val ≠ (f j).val ∧ baseAdj r (f i).val (f j).val = false) :
    S.card ≤ (rowGraph r.b r.baseRows).indepNum := by
  have hinj : Set.InjOn f S := by
    intro i hi j hj h
    exact by_contra fun hne => (hp i hi j hj hne).1 (congrArg Fin.val h)
  rw [← card_image_of_injOn hinj]
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy hne h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have he := (base_edge r _ _).mp h
  rw [(hp i hi j hj (fun e => hne (congrArg f e))).2] at he
  contradiction

theorem centres_lower (r : Recipe) (hc : CentresIndependent r) :
    z r ≤ (rowGraph r.b r.baseRows).indepNum := by
  simpa using card_le_base (r := r) univ (centre r) (fun i _ j _ => hc i j)

private theorem qDecode_inj (r : Recipe) :
    Function.Injective (fun i : Fin (r.b + z r) => qDecode r i.val) := by
  let index : QVertex r → Nat := Sum.elim Fin.val (fun c => r.b + c.val)
  have hi (i : Fin (r.b + z r)) : index (qDecode r i.val) = i.val := by
    by_cases h : i.val < r.b
    · simp [index, qDecode, h, mkFin, Nat.mod_eq_of_lt h]
    · have hlt : i.val - r.b < z r := by omega
      simp [index, qDecode, h, mkFin, Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (le_of_not_gt h)]
  intro i j e
  apply Fin.ext
  exact (hi i).symm.trans ((congrArg index e).trans (hi j))

private def project (r : Recipe) : QVertex r → Fin r.b := Sum.elim id (centre r)

private theorem project_pair (r : Recipe) (hc : CentresIndependent r)
    (a b : QVertex r) (hne : a ≠ b) (hn : qAdj r a b ≠ true) :
    (project r a).val ≠ (project r b).val ∧
      baseAdj r (project r a).val (project r b).val = false := by
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      exact ⟨fun e => hne (congrArg Sum.inl (Fin.ext e)), Bool.eq_false_iff.mpr hn⟩
    | inr c =>
      simpa [project, centre, qAdj, extraOldAdj] using hn
  | inr c =>
    cases b with
    | inl u =>
      rw [CappedBaseChecks.base_symmetric r, ne_comm]
      simpa [project, centre, qAdj, extraOldAdj] using hn
    | inr d => exact hc c d (fun e => hne (congrArg Sum.inr e))

theorem quotient_alpha_upper (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (hc : CentresIndependent r) :
    (qSemanticGraphFin r hsym).indepNum ≤ (rowGraph r.b r.baseRows).indepNum := by
  obtain ⟨S, hS⟩ := (qSemanticGraphFin r hsym).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  apply card_le_base (r := r) S (fun i => project r (qDecode r i.val))
  intro i hi j hj hne
  exact project_pair r hc _ _ (fun e => hne (qDecode_inj r e))
    (fun h => hS.isIndepSet hi hj hne ⟨hne, h⟩)

theorem quotient_alpha_eq (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (hc : CentresIndependent r) :
    (qSemanticGraphFin r hsym).indepNum = (rowGraph r.b r.baseRows).indepNum := by
  refine le_antisymm (quotient_alpha_upper r hsym hc) ?_
  obtain ⟨S, hS⟩ := (rowGraph r.b r.baseRows).exists_isNIndepSet_indepNum
  let f (u : Fin r.b) := qIndexFin r (.inl (u, 0))
  have finj : Function.Injective f := by
    intro u v e
    simpa [f, qIndexFin, Fin.ext_iff] using e
  rw [← hS.card_eq, ← card_image_of_injective S finj]
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy hne h
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  apply hS.isIndepSet hu hv (fun e => hne (congrArg f e))
  apply (base_edge r u v).mpr
  have hq := h.2
  unfold f at hq
  rw [qIndex_decode, qIndex_decode] at hq
  exact hq

/-- Record the two budgets for a maximum independent set along with
the exact decomposition of its size into old and new vertices. -/
private theorem maximum_chain (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (hc : CentresIndependent r) :
    ∃ m k f score, Capped21.Chain m f score ∧
      m + k ≤ (rowGraph r.b r.baseRows).indepNum ∧ k ≤ (z r + 1) / 2 ∧
      (semanticGraph r hsym).indepNum = score + k := by
  obtain ⟨S, hS⟩ := (semanticGraph r hsym).exists_isNIndepSet_indepNum
  have hcl := (isClique_compl _).mpr hS.isIndepSet
  let c := chainCertificate_of_independent hsym hcl
  refine ⟨c.m, c.k, c.f, c.score, c.chain, ?_, ?_, hS.card_eq.symm.trans c.hcard⟩
  · rw [c.hmk]
    exact ((isClique_compl _).mp (quotient_image_isClique hsym hcl)).card_le_indepNum.trans
      (quotient_alpha_upper r hsym hc)
  · rw [c.hk]
    exact extra_card_le hcl

/-- The shorter chains can gain one more label than the long chains. -/
theorem alpha_upper_six (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (hc : CentresIndependent r) :
    (semanticGraph r hsym).indepNum ≤ (rowGraph r.b r.baseRows).indepNum + 6 := by
  obtain ⟨m, k, f, score, h, hq, _, he⟩ := maximum_chain r hsym hc
  have hbound := CappedKernelChain.score_le_value h
  have hv : CappedKernelChain.value m ≤ m + 6 := by
    unfold CappedKernelChain.value
    split_ifs <;> omega
  omega

theorem alpha_upper (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (hc : CentresIndependent r)
    (hsize : (z r + 1) / 2 + 5 ≤ (rowGraph r.b r.baseRows).indepNum) :
    (semanticGraph r hsym).indepNum ≤ (rowGraph r.b r.baseRows).indepNum + 5 := by
  obtain ⟨m, k, f, score, h, hq, hk, he⟩ := maximum_chain r hsym hc
  have hext := Capped21.chain_zero_extend m (5 - m) f score h
  have hbound := CappedKernelChain.bound hext (by omega)
  omega

private def lastLabels : Finset (Fin 21) := {1, 4, 10, 13, 16, 19}

private theorem lastLabels_unit :
    ∀ x ∈ lastLabels, ∀ y ∈ lastLabels, unitAdj x.val y.val = false := by
  decide +kernel

private theorem lastLabels_cross :
    ∀ y ∈ lastLabels, crossAdj 0 y.val = false := by
  decide +kernel

private theorem base_independent {r : Recipe} {S : Finset (Fin r.b)}
    (hS : (rowGraph r.b r.baseRows).IsIndepSet S)
    {u v : Fin r.b} (hu : u ∈ S) (hv : v ∈ S) : baseAdj r u.val v.val = false := by
  by_cases he : u = v
  · simp [baseAdj, he]
  · exact Bool.eq_false_iff.mpr fun e => hS hu hv he ((base_edge r u v).mpr e)

/-- Take label zero in all but the last block of a maximum independent set,
and six mutually nonadjacent labels in the last block. -/
theorem alpha_lower (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u) :
    (rowGraph r.b r.baseRows).indepNum + 5 ≤ (semanticGraph r hsym).indepNum := by
  obtain ⟨S, hS⟩ := (rowGraph r.b r.baseRows).exists_isNIndepSet_indepNum
  have hpos : 0 < S.card := by
    let a : Fin r.b := ⟨0, r.hb⟩
    have ha : (rowGraph r.b r.baseRows).IsIndepSet ({a} : Finset (Fin r.b)) := by
      simp [SimpleGraph.isIndepSet_iff]
    rw [hS.card_eq]
    simpa [Nat.lt_iff_add_one_le] using ha.card_le_indepNum
  let m := S.max' (Finset.card_pos.mp hpos)
  have hm : m ∈ S := S.max'_mem _
  let f : Fin r.b ↪ Vertex r.b (z r) :=
    ⟨fun u => .inl (u, 0), by intro a b h; simpa using h⟩
  let g : Fin 21 ↪ Vertex r.b (z r) :=
    ⟨fun y => .inl (m, y), by intro a b h; simpa using h⟩
  have hdis : Disjoint ((S.erase m).map f) (lastLabels.map g) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨y, _, he⟩ := Finset.mem_map.mp hq
    exact (Finset.mem_erase.mp hu).1 (congrArg Prod.fst (Sum.inl.inj he).symm)
  have hmix {u : Fin r.b} {y : Fin 21} (hu : u ∈ S.erase m) (hy : y ∈ lastLabels) :
      ¬ (semanticGraph r hsym).Adj (f u) (g y) := by
    obtain ⟨hne, hus⟩ := Finset.mem_erase.mp hu
    have hlt : u.val < m.val := Fin.lt_def.mp (lt_of_le_of_ne (S.le_max' u hus) hne)
    change ¬ oldAdj r u 0 m y = true
    simp [oldAdj, hlt.ne, hlt, base_independent hS.isIndepSet hus hm, lastLabels_cross y hy]
  have hind : (semanticGraph r hsym).IsIndepSet
      (((S.erase m).map f ∪ lastLabels.map g : Finset _) : Set _) := by
    intro p hp q hq _
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_map] at hp hq
    rcases hp with ⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hq with ⟨v, hv, rfl⟩ | ⟨y, hy, rfl⟩
    · have hb := base_independent hS.isIndepSet
        (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
      change ¬ oldAdj r u 0 v 0 = true
      simp [oldAdj, hb, show unitAdj 0 0 = false by decide, show crossAdj 0 0 = false by decide]
    · exact hmix hu hy
    · exact fun he => hmix hv hx he.symm
    · change ¬ oldAdj r m x m y = true
      simp [oldAdj, lastLabels_unit x hx y hy]
  have hcard := hind.card_le_indepNum
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem hm, show lastLabels.card = 6 by decide +kernel] at hcard
  rw [← hS.card_eq]
  omega

end CappedTheory
