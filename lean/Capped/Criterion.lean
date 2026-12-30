import Capped.Short
import Capped.RedIff
import Capped.RedLabels

/-! Passing from the block description to the numbered graph is bijective.
This allows both the necessary and sufficient conditions to use exactly
the vertex order of the files. -/
namespace CappedTheory
open CappedSemantic CappedRowsBridge CappedDecodeBridge SimpleGraph Witness
  CappedKernelRed CappedQuotientProjection

theorem baseSymm (r : Recipe) :
    ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u :=
  fun {_ _} _ _ => CappedBaseChecks.base_symmetric r _ _

noncomputable def numbering (r : Recipe) :
    semanticGraphFin r ≃g semanticGraph r (baseSymm r) := by
  rw [semanticGraphFin_eq_comap r (baseSymm r)]
  have bij : Function.Bijective (decodeFin r) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨decode_injective r, by rw [Fintype.card_fin, vertex_card]; rfl⟩
  exact Iso.comap (Equiv.ofBijective _ bij) _

theorem free_iff {V : Type} [Finite V] {G : SimpleGraph V} {k : Nat} :
    G.CliqueFree k ↔ G.cliqueNum < k := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    exact clique_card_lt_of_cliqueFree h hs.isClique
  · intro h s hs
    have hc := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hc
    exact (not_lt_of_ge hc) h

private theorem independent_mono {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum ≤ H.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl, ← Nat.lt_succ_iff, ← free_iff]
  exact CliqueFree.comap (Embedding.complEquiv e.toEmbedding).isContained
    (free_iff.mpr (Nat.lt_succ_self _))

private theorem numbered_indep (r : Recipe) :
    (semanticGraphFin r).indepNum = (semanticGraph r (baseSymm r)).indepNum :=
  le_antisymm (independent_mono (numbering r)) (independent_mono (numbering r).symm)

/-- The twelve forbidden ordered configurations and triangles are
also necessary. In both cases there is an explicit lift to eight old
vertices forming a clique. -/
theorem red_iff (r : Recipe) (hc : CentresIndependent r) :
    (semanticGraphFin r).CliqueFree 8 ↔ TriangleFree r ∧ NoPatterns r := by
  constructor
  · intro h
    exact red_necessary (h.comap (numbering r).symm.isContained)
  · rintro ⟨ht, hp⟩
    have h := red_of_singletons ht hc (noSingletons_of_patterns ht hp) (baseSymm r)
    exact h.comap (numbering r).isContained

/-- The matching does not increase the optimum beyond the score
obtainable on a maximum independent set of base blocks. -/
theorem independence (r : Recipe) (hc : CentresIndependent r) (hz : 10 ≤ z r) :
    (semanticGraphFin r).indepNum = (rowGraph r.b r.baseRows).indepNum + 5 := by
  have hb := centres_lower r hc
  rw [numbered_indep]
  exact le_antisymm (alpha_upper r (baseSymm r) hc (by omega)) (alpha_lower r (baseSymm r))

/-- If the centres form a maximum independent set, the difference
between the two independence numbers drops from six to five precisely
at ten centres. -/
theorem independence_of_maximum (r : Recipe) (hc : CentresIndependent r)
    (ha : (rowGraph r.b r.baseRows).indepNum = z r) :
    (semanticGraphFin r).indepNum = z r + (if 10 ≤ z r then 5 else 6) := by
  split
  · rename_i hz
    rw [independence r hc hz, ha]
  · rename_i hz
    rw [numbered_indep]
    have hu := alpha_upper_six r (baseSymm r) hc
    rw [ha] at hu
    exact le_antisymm hu (small_lower r (baseSymm r) hc (by omega))

/-- The complement condition forces the centres to be a maximum
independent set. Fewer than ten centres can never suffice. -/
theorem blue_iff (r : Recipe) (hc : CentresIndependent r) :
    (semanticGraphFin r)ᶜ.CliqueFree r.t ↔
      10 ≤ z r ∧ (rowGraph r.b r.baseRows).indepNum = z r := by
  have ht : r.t = z r + 6 := by
    have := r.hz
    unfold z
    omega
  have hb := centres_lower r hc
  rw [free_iff, cliqueNum_compl]
  constructor
  · intro h
    have hz : 10 ≤ z r := by
      by_contra! hz
      have hl := small_lower r (baseSymm r) hc hz
      rw [numbered_indep] at h
      omega
    rw [independence r hc hz] at h
    exact ⟨hz, by omega⟩
  · rintro ⟨hz, ha⟩
    rw [independence r hc hz, ha]
    omega

/-- A necessary and sufficient condition on the smaller ordered graph.
The only hypothesis is that the centres are distinct and independent.
The threshold and the extremality of the centres are conclusions. -/
theorem criterion (r : Recipe) (hc : CentresIndependent r) :
    ((semanticGraphFin r).CliqueFree 8 ∧ (semanticGraphFin r)ᶜ.CliqueFree r.t) ↔
      10 ≤ z r ∧ TriangleFree r ∧ NoPatterns r ∧
        (rowGraph r.b r.baseRows).indepNum = z r := by
  rw [red_iff r hc, blue_iff r hc]
  exact ⟨fun ⟨⟨ht, hp⟩, hz, ha⟩ => ⟨hz, ht, hp, ha⟩,
         fun ⟨hz, ht, hp, ha⟩ => ⟨⟨ht, hp⟩, hz, ha⟩⟩

/-- A direct lower bound from conditions on the smaller ordered graph. -/
theorem lower_of_base (r : Recipe) (hc : CentresIndependent r) (hz : 10 ≤ z r)
    (ht : TriangleFree r) (hp : NoPatterns r)
    (ha : (rowGraph r.b r.baseRows).indepNum = z r) :
    21 * r.b + z r < ramsey 8 r.t := by
  obtain ⟨hred, hblue⟩ := (criterion r hc).mpr ⟨hz, ht, hp, ha⟩
  exact lt_ramsey fun h => (h (semanticGraphFin r)).elim
    (fun h => h hred) (fun h => h hblue)

end CappedTheory
