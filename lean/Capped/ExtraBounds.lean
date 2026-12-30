import Capped.Projection

/-! An independent set meets each matched pair of extras at most once. -/
namespace CappedExtraBounds
open CappedSemantic CappedQuotientProjection SimpleGraph Finset

lemma one_bit_apart {a b : Nat} (he : a / 2 = b / 2) (hne : a ≠ b) :
    a ^^^ b = 1 := by
  have hdiv : (a ^^^ b) / 2 = 0 := by rw [Nat.xor_div_two, he, Nat.xor_self]
  have hzero : a ^^^ b ≠ 0 := by
    intro h
    apply hne
    have h' := congrArg (fun x => x ^^^ b) h
    simpa [Nat.xor_assoc] using h'
  omega

theorem extra_card_le {r : Recipe}
    {hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u}
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set _)) :
    (extraPart S).card ≤ (z r + 1) / 2 := by
  classical
  let pair : Vertex r.b (z r) → Nat := Sum.elim (fun _ => 0) (fun c => c.val / 2)
  have hinj : Set.InjOn pair (extraPart S) := by
    intro a ha b hb hab
    cases a with
    | inl => simp [extraPart] at ha
    | inr c =>
      cases b with
      | inl => simp [extraPart] at hb
      | inr d =>
        by_contra hne
        have hn : c.val ≠ d.val := fun h => hne (congrArg Sum.inr (Fin.ext h))
        have hx := one_bit_apart (show c.val / 2 = d.val / 2 from hab) hn
        have h := hS (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne
        apply h.2
        simp [semanticGraph, adj, extraExtraAdj, hx]
  have sub : (extraPart S).image pair ⊆ range ((z r + 1) / 2) := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    cases a with
    | inl => simp [extraPart] at ha
    | inr c =>
      apply mem_range.mpr
      change c.val / 2 < _
      omega
  simpa [card_image_of_injOn hinj] using card_le_card sub

end CappedExtraBounds
