import Capped.Recipes

/-! Structural obligations for excluding an eight-clique in the lift. -/

namespace CappedKernelRed
open CappedSemantic

def TriangleFree (r : Recipe) : Prop :=
  ∀ u v w : Fin r.b, baseAdj r u.val v.val = true →
    baseAdj r v.val w.val = true → baseAdj r u.val w.val = true → False

def CentresIndependent (r : Recipe) : Prop :=
  ∀ i j : Fin (z r), i ≠ j →
    r.centres[i.val]! ≠ r.centres[j.val]! ∧
    baseAdj r r.centres[i.val]! r.centres[j.val]! = false

def NoSingletons (r : Recipe) : Prop :=
  ∀ (u : Fin 8 → Fin r.b) (x : Fin 8 → Fin 21), StrictMono u →
    (∀ i j : Fin 8, i < j → baseAdj r (u i).val (u j).val = true ∨
      crossAdj (x i).val (x j).val = true) → False

/-- An upper-triangular bit at position 8*i+j requests the base edge (i,j). -/
def patterns : List Nat := [
  140740723240984, 552454860872, 550836936760, 36029074055913528,
  278105438352, 826795911224, 140739111579676, 141562128394252,
  140740984336404, 141290470666276, 553518133300, 552454866994
]

def NoPatterns (r : Recipe) : Prop :=
  ∀ p ∈ patterns, ∀ u : Fin 8 → Fin r.b, StrictMono u →
    (∀ i j : Fin 8, i < j → p.testBit (8 * i.val + j.val) = true →
      baseAdj r (u i).val (u j).val = true) → False

end CappedKernelRed
