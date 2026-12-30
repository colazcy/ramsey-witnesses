import Capped.RedBase
import Capped.RedReduce
import Capped.RedPatterns
import Capped.Matrix
import Capped.Blue
import Capped.Q16
import Capped.Q17
import Capped.Q18
import Capped.Q20
import Capped.Q21

/-!
# Five capped lifts

The two colours are tested on the same explicit graph. In each instance
the strict lower triangle is the one in the accompanying matrix file.
Only the row lists and the proof terms below are required by Lean.
-/
namespace CappedKernelFive
open SimpleGraph Witness CappedSemantic CappedRecipes CappedMatrixData
  CappedKernelRed CappedKernelMatrix CappedKernelBlue CappedDecodeBridge CappedRowsBridge

/-- Combine the structural red exclusion, the blue bound and the identity
of the row encoding. The embedding also preserves complement adjacency. -/
theorem witness {r : Recipe} {rows : List Nat} {t : Nat}
    (ht : TriangleFree r) (hc : CentresIndependent r) (hp : NoPatterns r)
    (hrows : semanticRows r = rows)
    (hblue : (semanticGraph r (fun {_ _} _ _ =>
      CappedBaseChecks.base_symmetric r _ _))ᶜ.CliqueFree t) :
    (rowGraph (n r) rows).CliqueFree 8 ∧ (rowGraph (n r) rows)ᶜ.CliqueFree t := by
  let hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u :=
    fun {_ _} _ _ => CappedBaseChecks.base_symmetric r _ _
  have hred := red_of_singletons ht hc (noSingletons_of_patterns ht hp) hsym
  subst rows
  change (semanticGraphFin r).CliqueFree 8 ∧ (semanticGraphFin r)ᶜ.CliqueFree t
  rw [semanticGraphFin_eq_comap r hsym]
  let e : Fin (n r) ↪ Vertex r.b (z r) := ⟨decodeFin r, decode_injective r⟩
  constructor
  · exact hred.comap ⟨⟨(Embedding.comap e _).toHom, e.injective⟩⟩
  · refine hblue.comap ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro x y hxy
    exact ⟨e.injective.ne hxy.1, hxy.2⟩

private theorem lower {n t : Nat} {G : SimpleGraph (Fin n)}
    (h : G.CliqueFree 8 ∧ Gᶜ.CliqueFree t) : n < ramsey 8 t :=
  lt_ramsey fun hr => (hr G).elim (fun hf => hf h.1) (fun hf => hf h.2)

theorem r8_16_witness :
    (rowGraph 976 rows_r8_16).CliqueFree 8 ∧
    (rowGraph 976 rows_r8_16)ᶜ.CliqueFree 16 :=
  witness r8_16_triangle r8_16_centres r8_16_patterns r8_16_eq
    (r8_16_blue CappedKernelQ16.checked)

theorem r8_16_lower : 976 < ramsey 8 16 := lower r8_16_witness

theorem r8_17_witness :
    (rowGraph 1103 rows_r8_17).CliqueFree 8 ∧
    (rowGraph 1103 rows_r8_17)ᶜ.CliqueFree 17 :=
  witness r8_17_triangle r8_17_centres r8_17_patterns r8_17_eq
    (r8_17_blue CappedKernelQ17.checked)

theorem r8_17_lower : 1103 < ramsey 8 17 := lower r8_17_witness

theorem r8_18_witness :
    (rowGraph 1272 rows_r8_18).CliqueFree 8 ∧
    (rowGraph 1272 rows_r8_18)ᶜ.CliqueFree 18 :=
  witness r8_18_triangle r8_18_centres r8_18_patterns r8_18_eq
    (r8_18_blue CappedKernelQ18.checked)

theorem r8_18_lower : 1272 < ramsey 8 18 := lower r8_18_witness

theorem r8_20_witness :
    (rowGraph 1547 rows_r8_20).CliqueFree 8 ∧
    (rowGraph 1547 rows_r8_20)ᶜ.CliqueFree 20 :=
  witness r8_20_triangle r8_20_centres r8_20_patterns r8_20_eq
    (r8_20_blue CappedKernelQ20.checked)

theorem r8_20_lower : 1547 < ramsey 8 20 := lower r8_20_witness

theorem r8_21_witness :
    (rowGraph 1716 rows_r8_21).CliqueFree 8 ∧
    (rowGraph 1716 rows_r8_21)ᶜ.CliqueFree 21 :=
  witness r8_21_triangle r8_21_centres r8_21_patterns r8_21_eq
    (r8_21_blue CappedKernelQ21.checked)

theorem r8_21_lower : 1716 < ramsey 8 21 := lower r8_21_witness

theorem all_five :
    977 ≤ ramsey 8 16 ∧ 1104 ≤ ramsey 8 17 ∧ 1273 ≤ ramsey 8 18 ∧
    1548 ≤ ramsey 8 20 ∧ 1717 ≤ ramsey 8 21 :=
  ⟨r8_16_lower, r8_17_lower, r8_18_lower, r8_20_lower, r8_21_lower⟩

end CappedKernelFive
