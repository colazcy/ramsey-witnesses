import Capped.Chain
import Capped.ChainExtraction
import Capped.ExtraBounds

/- Lift the five quotient clique bounds through the verified chain invariant. -/

namespace CappedKernelBlue
open CappedSemantic CappedRecipes CappedQuotientSemantic CappedQuotientProjection
  CappedExtraBounds CappedChainExtraction SimpleGraph Witness

private theorem symm (r : Recipe) :
    ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u :=
  fun {_ _} _ _ => CappedBaseChecks.base_symmetric r _ _

/- Each occupied old block contributes one quotient vertex. If there are
   fewer than five such blocks, append empty blocks until the chain has
   length five. The bound on extra vertices leaves enough room for this. -/
private theorem blue {r : Recipe} {rows : List Nat} {q : Nat}
    (hrows : rowGraph (r.b + z r) rows = qRowGraph r)
    (hq : (rowGraph (r.b + z r) rows)ᶜ.CliqueFree q)
    (hk : (z r + 1) / 2 + 5 < q) : (semanticGraph r (symm r))ᶜ.CliqueFree (q + 5) := by
  rw [hrows, qRowGraph_eq_qSemanticGraphFin (symm r) (qAdjAgreement_eq_true r)] at hq
  intro S hS
  obtain ⟨hcl, hsize⟩ := (isNClique_iff _).mp hS
  let c := chainCertificate_of_independent (symm r) hcl
  have hqcard : c.m + c.k < q := by
    rw [c.hmk]
    exact quotient_image_card_lt (symm r) hq hcl
  have hkcard : c.k ≤ (z r + 1) / 2 := by
    rw [c.hk]
    exact extra_card_le hcl
  have hext := Capped21.chain_zero_extend c.m (5 - c.m) c.f c.score c.chain
  have hbound := CappedKernelChain.bound hext (by omega)
  have hcard := c.hcard
  omega

theorem r8_16_blue (hq : (rowGraph 56 CappedQData16.qRows)ᶜ.CliqueFree 11) :
    (semanticGraph r8_16 (fun {_ _} _ _ => CappedBaseChecks.base_symmetric r8_16 _ _))ᶜ.CliqueFree 16 :=
  blue q16_graph_eq_semantic hq (by decide)

theorem r8_17_blue (hq : (rowGraph 63 CappedQData17.qRows_r8_17)ᶜ.CliqueFree 12) :
    (semanticGraph r8_17 (fun {_ _} _ _ => CappedBaseChecks.base_symmetric r8_17 _ _))ᶜ.CliqueFree 17 :=
  blue q17_graph_eq_semantic hq (by decide)

theorem r8_18_blue (hq : (rowGraph 72 CappedQData18.qRows_r8_18)ᶜ.CliqueFree 13) :
    (semanticGraph r8_18 (fun {_ _} _ _ => CappedBaseChecks.base_symmetric r8_18 _ _))ᶜ.CliqueFree 18 :=
  blue q18_graph_eq_semantic hq (by decide)

theorem r8_20_blue (hq : (rowGraph 87 CappedQData20.qRows_r8_20)ᶜ.CliqueFree 15) :
    (semanticGraph r8_20 (fun {_ _} _ _ => CappedBaseChecks.base_symmetric r8_20 _ _))ᶜ.CliqueFree 20 :=
  blue q20_graph_eq_semantic hq (by decide)

theorem r8_21_blue (hq : (rowGraph 96 CappedQData21.qRows_r8_21)ᶜ.CliqueFree 16) :
    (semanticGraph r8_21 (fun {_ _} _ _ => CappedBaseChecks.base_symmetric r8_21 _ _))ᶜ.CliqueFree 21 :=
  blue q21_graph_eq_semantic hq (by decide)

end CappedKernelBlue
