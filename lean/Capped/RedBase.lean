import Capped.RedDefs

/-! Check the five small base graphs. For each directed edge, verify that
the source row records its target and that the two endpoint masks do not
intersect. A third vertex in a triangle would set a bit in both masks. -/

namespace CappedKernelRed
open CappedSemantic CappedRecipes Witness

private theorem triangle_of_disjoint {r : Recipe}
    (h : ∀ u v : Fin r.b, baseAdj r u.val v.val = true →
      (row r.baseRows u.val).testBit v.val = true ∧
      row r.baseRows u.val &&& row r.baseRows v.val = 0) :
    TriangleFree r := by
  intro u v w huv hvw huw
  have hbit := Nat.testBit_and (row r.baseRows u.val) (row r.baseRows v.val) w.val
  rw [(h u v huv).2, (h u w huw).1, (h v w hvw).1] at hbit
  simp at hbit

set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

theorem r8_16_triangle : TriangleFree r8_16 :=
  triangle_of_disjoint (by decide +kernel)

theorem r8_16_centres : CentresIndependent r8_16 := by
  unfold CentresIndependent
  decide +kernel

theorem r8_17_triangle : TriangleFree r8_17 :=
  triangle_of_disjoint (by decide +kernel)

theorem r8_17_centres : CentresIndependent r8_17 := by
  unfold CentresIndependent
  decide +kernel

theorem r8_18_triangle : TriangleFree r8_18 :=
  triangle_of_disjoint (by decide +kernel)

theorem r8_18_centres : CentresIndependent r8_18 := by
  unfold CentresIndependent
  decide +kernel

theorem r8_20_triangle : TriangleFree r8_20 :=
  triangle_of_disjoint (by decide +kernel)

theorem r8_20_centres : CentresIndependent r8_20 := by
  unfold CentresIndependent
  decide +kernel

theorem r8_21_triangle : TriangleFree r8_21 :=
  triangle_of_disjoint (by decide +kernel)

theorem r8_21_centres : CentresIndependent r8_21 := by
  unfold CentresIndependent
  decide +kernel

end CappedKernelRed
