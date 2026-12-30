import Capped.RedReduce

/-! Each excluded base configuration produces an eight-clique of old vertices. -/

namespace CappedKernelRed
open CappedSemantic SimpleGraph

variable {r : Recipe} {hsym : ∀ ⦃u v⦄, u < r.b → v < r.b →
    baseAdj r u v = baseAdj r v u}

private theorem forbid_old_eight (h : (semanticGraph r hsym).CliqueFree 8)
    (u : Fin 8 → Fin r.b) (x : Fin 8 → Fin 21)
    (he : ∀ i j : Fin 8, i < j → oldAdj r (u i) (x i) (u j) (x j) = true) :
    False := by
  let f : Fin 8 → Vertex r.b (z r) := fun i => Sum.inl (u i, x i)
  have hedges : ∀ ⦃i j⦄, i ≠ j → (semanticGraph r hsym).Adj (f i) (f j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact he i j hlt
    · exact Adj.symm (he j i hgt)
  let g : completeGraph (Fin 8) →g semanticGraph r hsym := ⟨f, fun hne => hedges hne⟩
  exact IsContained.not_cliqueFree ⟨g.toCopy g.injective_of_top_hom⟩ h

/-- A triangle contributes three, three and two vertices in its respective blocks. -/
private theorem triangleFree_of_red (h : (semanticGraph r hsym).CliqueFree 8) :
    TriangleFree r := by
  intro a b c hab hbc hac
  let u := fun i : Fin 8 => if i.val < 3 then a else if i.val < 6 then b else c
  let x := fun i : Fin 8 => (⟨i.val % 3, by omega⟩ : Fin 21)
  apply forbid_old_eight h u x
  intro i j hij
  by_cases hs : i.val / 3 = j.val / 3
  · have hu : u i = u j := by
      unfold u
      split_ifs <;> first | rfl | omega
    have hx : ∀ i j : Fin 8, i < j → i.val / 3 = j.val / 3 →
        unitAdj (i.val % 3) (j.val % 3) = true := by decide +kernel
    simpa only [oldAdj, hu, ite_true] using hx i j hij hs
  · have he : baseAdj r (u i).val (u j).val = true := by
      unfold u
      split_ifs <;> first | exact hab | exact hbc | exact hac | omega
    have hne : (u i).val ≠ (u j).val := fun eq => by simp [eq, baseAdj] at he
    simp [oldAdj, hne, he]

/-- One label assignment per entry of `patterns`, in the same order. -/
def labelAt : Fin patterns.length → Fin 8 → Fin 21 := ![
  ![0, 3, 6, 9, 0, 12, 3, 6], ![0, 3, 6, 9, 12, 3, 15, 6],
  ![0, 3, 6, 9, 15, 0, 6, 12], ![0, 3, 6, 9, 15, 0, 12, 6],
  ![0, 3, 6, 12, 18, 3, 6, 9], ![0, 3, 6, 18, 9, 0, 3, 6],
  ![0, 3, 9, 15, 0, 12, 3, 6], ![0, 3, 15, 0, 6, 12, 3, 6],
  ![0, 3, 15, 6, 0, 12, 3, 6], ![0, 3, 15, 6, 12, 18, 3, 6],
  ![0, 3, 15, 6, 18, 0, 3, 6], ![0, 9, 12, 3, 15, 0, 6, 12]
]

/-- The required base edges are exactly the pairs missed by the cross rule. -/
theorem labels_spec : ∀ (k : Fin patterns.length) (i j : Fin 8), i < j →
    patterns[k.val].testBit (8 * i.val + j.val) =
      !crossAdj (labelAt k i).val (labelAt k j).val := by
  decide +kernel

private theorem noPatterns_of_red (h : (semanticGraph r hsym).CliqueFree 8) :
    NoPatterns r := by
  intro p hp u hu he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  apply forbid_old_eight h u (labelAt ⟨k, hk⟩)
  intro i j hij
  have hl : (u i).val < (u j).val := hu hij
  simp only [oldAdj, hl, hl.ne, ite_false, ite_true]
  split
  · rfl
  · rename_i hn
    have hm := mt (he i j hij) hn
    simpa [labels_spec ⟨k, hk⟩ i j hij] using hm

theorem red_necessary (h : (semanticGraph r hsym).CliqueFree 8) :
    TriangleFree r ∧ NoPatterns r :=
  ⟨triangleFree_of_red h, noPatterns_of_red h⟩

end CappedKernelRed
