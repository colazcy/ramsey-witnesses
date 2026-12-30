import Capped
import FullMatrix.Text

/-! A single labelled Ramsey witness for each triple of literal files. -/
namespace CappedKernelFive
open CappedGraph6 CappedFullMatrix CappedSemantic SimpleGraph Witness

/-- The recipe, both encodings, the exact edge and clique counts, and
the Ramsey lower bound. The digest is the printed source identifier. -/
def Certificate (order t edges : Nat) (r : Recipe) (digest json g6 matrix : String) : Prop :=
  order < ramsey 8 t ∧ order = n r ∧ t = r.t ∧ 63 ≤ order ∧ order ≤ 258047 ∧
  CappedRecipeFiles.render r edges digest = json ∧
  ∃ rows : List Nat, semanticRows r = rows ∧
    let G := rowGraph order rows
    encode G = g6 ∧ render G = matrix ∧ G.edgeFinset.card = edges ∧
    G.CliqueFree 8 ∧ Gᶜ.CliqueFree t ∧ G.cliqueNum = 7 ∧ G.indepNum = t - 1

/-- Either graph file uniquely determines the labelled graph at its stated
order. Reading one suffices to recover both texts and all graph parameters. -/
theorem Certificate.properties {order t edges : Nat} {r : Recipe} {digest json g6 matrix : String}
    (h : Certificate order t edges r digest json g6 matrix)
    {G : SimpleGraph (Fin order)} [dG : DecidableRel G.Adj]
    (file : encode G = g6 ∨ render G = matrix) :
    encode G = g6 ∧ render G = matrix ∧ G.edgeFinset.card = edges ∧
      G.CliqueFree 8 ∧ Gᶜ.CliqueFree t ∧ G.cliqueNum = 7 ∧ G.indepNum = t - 1 := by
  obtain ⟨_, _, _, _, _, _, rows, _, hg, hm, hp⟩ := h
  have eq : G = rowGraph order rows := file.elim
    (fun h => encode_injective (h.trans hg.symm))
    (fun h => render_injective (h.trans hm.symm))
  subst G
  have eqd : dG = decidableRow := Subsingleton.elim _ _
  subst dG
  exact ⟨hg, hm, hp⟩

/-- For a certified triple, the four mathematical adjacency rules, the
graph6 text and the full matrix text characterize exactly the same graph.
In particular a reader may start from the construction without using a
binary row representation of the lift. -/
theorem Certificate.rules_iff_files {order t edges : Nat} {r : Recipe}
    {digest json g6 matrix : String} (h : Certificate order t edges r digest json g6 matrix)
    (G : SimpleGraph (Fin (n r))) [dG : DecidableRel G.Adj] :
    (CappedPaper.Rules (rowGraph r.b r.baseRows) (CappedTheory.centre r) G ↔ encode G = g6) ∧
    (CappedPaper.Rules (rowGraph r.b r.baseRows) (CappedTheory.centre r) G ↔ render G = matrix) := by
  obtain ⟨_, horder, _, _, _, _, rows, hrows, hg, hm, _⟩ := h
  subst order rows
  have hr := CappedPaper.from_recipe r
  have forwards (hg' : CappedPaper.Rules (rowGraph r.b r.baseRows) (CappedTheory.centre r) G) :
      encode G = g6 ∧ render G = matrix := by
    have e : G = rowGraph (n r) (semanticRows r) := hg'.unique hr
    subst G
    have d : dG = decidableRow := Subsingleton.elim _ _
    subst dG
    exact ⟨hg, hm⟩
  constructor
  · refine ⟨fun hg' => (forwards hg').1, fun e => ?_⟩
    have heq := encode_injective (e.trans hg.symm)
    subst G
    exact hr
  · refine ⟨fun hg' => (forwards hg').2, fun e => ?_⟩
    have heq := render_injective (e.trans hm.symm)
    subst G
    exact hr

end CappedKernelFive
