import Capped.Criterion
import Capped.Exact

/-! Recover the five base independence numbers from the checked
quotient graphs. Apply the general criterion to obtain the numerical
bounds directly from these smaller graphs. -/
namespace CappedTheory
open CappedSemantic CappedRecipes CappedQuotientSemantic CappedKernelRed CappedKernelFive
  Witness

private theorem from_quotient (r : Recipe) (hc : CentresIndependent r) {rows : List Nat}
    (hr : rowGraph (r.b + z r) rows = qRowGraph r)
    (he : (rowGraph (r.b + z r) rows).indepNum = z r) :
    (rowGraph r.b r.baseRows).indepNum = z r := by
  rw [hr, qRowGraph_eq_qSemanticGraphFin (baseSymm r) (qAdjAgreement_eq_true r),
    quotient_alpha_eq r (baseSymm r) hc] at he
  exact he

theorem r8_16_base :
    (rowGraph 46 r8_16.baseRows).indepNum = 10 :=
  from_quotient r8_16 r8_16_centres q16_graph_eq_semantic q16_exact

theorem r8_17_base :
    (rowGraph 52 r8_17.baseRows).indepNum = 11 :=
  from_quotient r8_17 r8_17_centres q17_graph_eq_semantic q17_exact

theorem r8_18_base :
    (rowGraph 60 r8_18.baseRows).indepNum = 12 :=
  from_quotient r8_18 r8_18_centres q18_graph_eq_semantic q18_exact

theorem r8_20_base :
    (rowGraph 73 r8_20.baseRows).indepNum = 14 :=
  from_quotient r8_20 r8_20_centres q20_graph_eq_semantic q20_exact

theorem r8_21_base :
    (rowGraph 81 r8_21.baseRows).indepNum = 15 :=
  from_quotient r8_21 r8_21_centres q21_graph_eq_semantic q21_exact

theorem five_from_bases :
    977 ≤ ramsey 8 16 ∧ 1104 ≤ ramsey 8 17 ∧ 1273 ≤ ramsey 8 18 ∧
    1548 ≤ ramsey 8 20 ∧ 1717 ≤ ramsey 8 21 :=
  ⟨lower_of_base r8_16 r8_16_centres (by decide) r8_16_triangle r8_16_patterns r8_16_base,
   lower_of_base r8_17 r8_17_centres (by decide) r8_17_triangle r8_17_patterns r8_17_base,
   lower_of_base r8_18 r8_18_centres (by decide) r8_18_triangle r8_18_patterns r8_18_base,
   lower_of_base r8_20 r8_20_centres (by decide) r8_20_triangle r8_20_patterns r8_20_base,
   lower_of_base r8_21 r8_21_centres (by decide) r8_21_triangle r8_21_patterns r8_21_base⟩

end CappedTheory
