import Capped.Quotient

/- Projection of an independent set in a capped lift to its quotient. -/
namespace CappedQuotientProjection
open CappedSemantic CappedRecipes CappedQuotientSemantic SimpleGraph Finset

def qIndexFin (r : Recipe) : Vertex r.b (z r) → Fin (r.b + z r)
  | Sum.inl p => ⟨p.1.val, by omega⟩
  | Sum.inr c => ⟨r.b + c.val, by omega⟩

lemma qIndexFin_extra_injective (r : Recipe) :
    Function.Injective (fun c : Fin (z r) => qIndexFin r (Sum.inr c)) := by
  intro c d h
  apply Fin.ext
  simp [qIndexFin] at h
  exact h

noncomputable def extraPart {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    Finset (Vertex r.b (z r)) :=
  by classical
     exact S.filter (fun a => match a with | Sum.inl _ => False | Sum.inr _ => True)

noncomputable def oldPart {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    Finset (Vertex r.b (z r)) :=
  by classical
     exact S.filter (fun a => match a with | Sum.inl _ => True | Sum.inr _ => False)

lemma oldPart_union_extraPart {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    oldPart S ∪ extraPart S = S := by
  classical
  ext a
  cases a <;> simp [oldPart, extraPart]

lemma oldPart_disjoint_extraPart {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    Disjoint (oldPart S) (extraPart S) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha hb
  cases a <;> simp [oldPart, extraPart] at ha hb

lemma card_oldPart_add_extraPart {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    (oldPart S).card + (extraPart S).card = S.card := by
  calc
    (oldPart S).card + (extraPart S).card =
        (oldPart S ∪ extraPart S).card :=
      (Finset.card_union_of_disjoint (oldPart_disjoint_extraPart S)).symm
    _ = S.card := by rw [oldPart_union_extraPart]

lemma quotient_image_card_eq_add {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    ((S.image (qIndexFin r)).card) =
      ((oldPart S).image (qIndexFin r)).card +
        ((extraPart S).image (qIndexFin r)).card := by
  classical
  have hu := congrArg (fun T : Finset (Vertex r.b (z r)) =>
      T.image (qIndexFin r)) (oldPart_union_extraPart S)
  have hd : Disjoint ((oldPart S).image (qIndexFin r))
      ((extraPart S).image (qIndexFin r)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hj
    cases a with
    | inl p => cases b with
      | inl q => simp [extraPart] at hb
      | inr c =>
        have hh := congrArg Fin.val hab
        simp [qIndexFin] at hh
        omega
    | inr c => cases b with
      | inl q =>
        have hh := congrArg Fin.val hab
        simp [qIndexFin] at hh
        omega
      | inr d => simp [oldPart] at ha
  rw [← hu, Finset.image_union, Finset.card_union_of_disjoint hd]

lemma card_image_qIndexFin_extraPart {r : Recipe}
    (S : Finset (Vertex r.b (z r))) :
    ((extraPart S).image (qIndexFin r)).card = (extraPart S).card := by
  apply (Finset.card_image_iff).2
  intro a ha b hb hab
  cases a with
  | inl p => simp [extraPart] at ha
  | inr c =>
    cases b with
    | inl q => simp [extraPart] at hb
    | inr d =>
      have hv : c = d := by
        apply Fin.ext
        simpa [qIndexFin] using congrArg Fin.val hab
      simp [hv]

lemma qIndex_decode (r : Recipe) (a : Vertex r.b (z r)) :
    qDecode r (qIndexFin r a).val =
      (match a with
       | Sum.inl p => Sum.inl p.1
       | Sum.inr c => Sum.inr c) := by
  cases a with
  | inl p =>
      simp [qIndexFin, qDecode, mkFin, Nat.mod_eq_of_lt p.1.isLt]
  | inr c =>
      simp [qIndexFin, qDecode, mkFin, Nat.mod_eq_of_lt c.isLt]

theorem qAdj_true_implies_adj (r : Recipe) (a b : Vertex r.b (z r))
    (h : qAdj r (qDecode r (qIndexFin r a).val)
      (qDecode r (qIndexFin r b).val) = true) :
    adj r a b = true := by
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      rw [qIndex_decode r (Sum.inl p), qIndex_decode r (Sum.inl q)] at h
      change oldAdj r p.1 p.2 q.1 q.2 = true
      by_cases he : p.1.val = q.1.val
      · simp [qAdj, baseAdj, he] at h
      · simp [qAdj] at h
        simp [oldAdj, he, h]
    | inr c =>
      rw [qIndex_decode r (Sum.inl p), qIndex_decode r (Sum.inr c)] at h
      change extraOldAdj r c p.1 p.2 = true
      simpa [qAdj, extraOldAdj] using h
  | inr c =>
    cases b with
    | inl p =>
      rw [qIndex_decode r (Sum.inr c), qIndex_decode r (Sum.inl p)] at h
      change extraOldAdj r c p.1 p.2 = true
      simpa [qAdj, extraOldAdj] using h
    | inr d =>
      rw [qIndex_decode r (Sum.inr c), qIndex_decode r (Sum.inr d)] at h
      change extraExtraAdj c d = true
      simpa [qAdj] using h

theorem quotient_image_isClique {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r)))) :
    (qSemanticGraphFin r hsym)ᶜ.IsClique
      ((S.image (qIndexFin r) : Finset (Fin (r.b + z r))) : Set (Fin (r.b + z r))) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  have hab : a ≠ b := by
    intro e
    apply hxy
    simp [e]
  have hqfalse : ¬ qAdj r (qDecode r (qIndexFin r a).val)
      (qDecode r (qIndexFin r b).val) = true := by
    intro hq
    have hadj := qAdj_true_implies_adj r a b hq
    have hn := hS (show a ∈ (S : Set _) from ha)
      (show b ∈ (S : Set _) from hb) hab
    rw [compl_adj] at hn
    exact hn.2 hadj
  rw [compl_adj]
  exact ⟨hxy, by intro hq; exact hqfalse hq.2⟩

lemma clique_card_lt_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    {k : Nat} {S : Finset V} (hfree : G.CliqueFree k)
    (hcl : G.IsClique (S : Set V)) : S.card < k := by
  by_contra hn
  have hk : k ≤ S.card := Nat.le_of_not_gt hn
  obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hk
  apply hfree T
  exact (SimpleGraph.isNClique_iff G).2 ⟨Set.Pairwise.mono (by
    intro x hx
    exact hTS hx) hcl, hTc⟩

/- The projection of an independent set has the advertised finite quotient
   cardinal bound.  This is the reusable graph-theoretic endpoint of the
   quotient projection, independent of how the later 21-label DP is applied. -/
lemma quotient_image_card_lt {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))} {k : Nat}
    (hfree : (qSemanticGraphFin r hsym)ᶜ.CliqueFree k)
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r)))) :
    (S.image (qIndexFin r)).card < k := by
  apply clique_card_lt_of_cliqueFree hfree
  exact quotient_image_isClique hsym hS

end CappedQuotientProjection
