import Capped.MaskFinset
import Capped.Projection
import Capped.OptionLemmas

/- Extraction of one old 21-label block from a semantic independent set. -/

namespace CappedBlockExtraction
open Capped21 CappedSemantic CappedQuotientProjection SimpleGraph Finset

def blockSlice {r : Recipe} (S : Finset (Vertex r.b (z r))) (u : Fin r.b) :
    Finset (Fin 21) :=
  Finset.univ.filter (fun x => (Sum.inl (u, x) : Vertex r.b (z r)) ∈ S)

def blockMask {r : Recipe} (S : Finset (Vertex r.b (z r))) (u : Fin r.b) : Nat :=
  CappedMaskFinset.maskOfFinset (blockSlice S u)

lemma mem_blockSlice {r : Recipe} {S : Finset (Vertex r.b (z r))} {u : Fin r.b}
    {x : Fin 21} : x ∈ blockSlice S u ↔
      (Sum.inl (u, x) : Vertex r.b (z r)) ∈ S := by
  simp [blockSlice]

lemma blockMask_bit {r : Recipe} {S : Finset (Vertex r.b (z r))} {u : Fin r.b}
    (x : Fin 21) : Capped21.bit (blockMask S u) x.val =
      ((Sum.inl (u, x) : Vertex r.b (z r)) ∈ S) := by
  simp only [blockMask]
  rw [CappedMaskFinset.maskOfFinset_bit]
  simp [mem_blockSlice]

lemma block_unitFree {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))} {u : Fin r.b}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r)))) :
    unitFree (blockMask S u) = true := by
  unfold unitFree
  apply List.all_eq_true.mpr
  intro i hi
  have hi_lt : i < 21 := by simpa [List.mem_range] using hi
  apply List.all_eq_true.mpr
  intro j hj
  have hj_lt : j < 21 := by simpa [List.mem_range] using hj
  by_cases hbits : Capped21.bit (blockMask S u) i && Capped21.bit (blockMask S u) j
  · have hbi : Capped21.bit (blockMask S u) i = true := by
      by_contra h
      simp [h] at hbits
    have hbj : Capped21.bit (blockMask S u) j = true := by
      by_contra h
      simp [h] at hbits
    have hmi : (Sum.inl (u, (⟨i, hi_lt⟩ : Fin 21)) : Vertex r.b (z r)) ∈ S := by
      have hx : (⟨i, hi_lt⟩ : Fin 21) ∈ blockSlice S u := by
        rw [← CappedMaskFinset.maskOfFinset_bit]
        exact hbi
      exact (mem_blockSlice).mp hx
    have hmj : (Sum.inl (u, (⟨j, hj_lt⟩ : Fin 21)) : Vertex r.b (z r)) ∈ S := by
      have hx : (⟨j, hj_lt⟩ : Fin 21) ∈ blockSlice S u := by
        rw [← CappedMaskFinset.maskOfFinset_bit]
        exact hbj
      exact (mem_blockSlice).mp hx
    by_cases hij : i = j
    · subst j
      simp [CappedSemantic.unitAdj]
    · have hne : (Sum.inl (u, (⟨i, hi_lt⟩ : Fin 21)) : Vertex r.b (z r)) ≠
          Sum.inl (u, (⟨j, hj_lt⟩ : Fin 21)) := by
        intro he
        have hp : (u, (⟨i, hi_lt⟩ : Fin 21)) = (u, (⟨j, hj_lt⟩ : Fin 21)) :=
          Sum.inl.inj he
        have hv := congrArg Prod.snd hp
        have heq : i = j := by
          simpa using congrArg Fin.val hv
        exact hij heq
      have hn := hS (by simpa using hmi) (by simpa using hmj) hne
      rw [compl_adj] at hn
      have hu : unitAdj i j = false := by
        have hneq : unitAdj i j ≠ true := by
          intro htrue
          apply hn.2
          simpa [semanticGraph, adj, oldAdj] using htrue
        simpa using hneq
      simp [hbits, hu]
  · simp [hbits]

lemma block_validOption {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))} {u : Fin r.b}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r)))) :
    validOption (blockMask S u) = true := by
  exact validOption_of_unitFree (CappedMaskFinset.maskOfFinset_lt (blockSlice S u))
    (block_unitFree hsym hS)

end CappedBlockExtraction
