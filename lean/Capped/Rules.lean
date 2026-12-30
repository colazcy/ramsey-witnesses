import Capped.Criterion

/-!
# The construction in graph-theoretic notation

The four clauses of `Rules` use the original vertex numbers. No decidability
assumption on the base or lifted graph is needed. The two operations on
labels are the gcd test inside a block and the directed difference test
between distinct blocks. The relation uniquely determines the lift.
-/
namespace CappedPaper
open CappedSemantic CappedRowsBridge CappedDecodeBridge CappedTheory Witness SimpleGraph

variable {b z : Nat}

def D : Finset Nat := {3, 6, 7, 12, 14}

def diff (x y : Fin 21) : Nat := (y.val + 21 - x.val) % 21

def old (z : Nat) (u : Fin b) (x : Fin 21) : Fin (21 * b + z) :=
  ⟨21 * u.val + x.val, by omega⟩

def extra (b : Nat) (i : Fin z) : Fin (21 * b + z) :=
  ⟨21 * b + i.val, by omega⟩

/-- The ordered base, chosen centres and graph on the labelled vertex set. -/
structure Rules (B : SimpleGraph (Fin b)) (c : Fin z → Fin b)
    (G : SimpleGraph (Fin (21 * b + z))) : Prop where
  within (u : Fin b) (x y : Fin 21) :
    G.Adj (old z u x) (old z u y) ↔ Nat.Coprime (diff x y) 21
  between (u v : Fin b) (huv : u < v) (x y : Fin 21) :
    G.Adj (old z u x) (old z v y) ↔ B.Adj u v ∨ diff x y ∈ D
  closed (i : Fin z) (u : Fin b) (x : Fin 21) :
    G.Adj (extra b i) (old z u x) ↔ u = c i ∨ B.Adj u (c i)
  matching (i j : Fin z) :
    G.Adj (extra b i) (extra b j) ↔ i ≠ j ∧ i.val / 2 = j.val / 2

theorem within_spec : ∀ x y : Fin 21,
    unitAdj x.val y.val = true ↔ Nat.Coprime (diff x y) 21 := by
  decide +kernel

theorem between_spec : ∀ x y : Fin 21,
    crossAdj x.val y.val = true ↔ diff x y ∈ D := by
  decide +kernel

theorem matching_spec (i j : Fin z) :
    extraExtraAdj i.val j.val = true ↔ i ≠ j ∧ i.val / 2 = j.val / 2 := by
  rw [extraExtraAdj, Nat.beq_eq]
  constructor
  · intro h
    have hn : i ≠ j := by
      rintro rfl
      simp at h
    have he : (i.val / 2) ^^^ (j.val / 2) = 0 := by
      rw [← Nat.xor_div_two, h]
    refine ⟨hn, ?_⟩
    have := congrArg (fun a => a ^^^ (j.val / 2)) he
    simpa [Nat.xor_assoc] using this
  · rintro ⟨hn, he⟩
    exact CappedExtraBounds.one_bit_apart he (fun h => hn (Fin.ext h))

private theorem old_decode (r : Recipe) (u : Fin r.b) (x : Fin 21) :
    decodeFin r (old (CappedSemantic.z r) u x) = .inl (u, x) := by
  have hl : 21 * u.val + x.val < 21 * r.b := by omega
  have hq : (21 * u.val + x.val) / 21 = u.val := by omega
  have hm : (21 * u.val + x.val) % 21 = x.val := by omega
  simp [decodeFin, old, decode, hl, hq, hm, mkFin, Nat.mod_eq_of_lt u.isLt]

private theorem extra_decode (r : Recipe) (i : Fin (CappedSemantic.z r)) :
    decodeFin r (extra r.b i) = .inr i := by
  simp [decodeFin, extra, decode, mkFin, Nat.mod_eq_of_lt i.isLt]

/-- The row graph computed from a recipe satisfies the four clauses literally. -/
theorem from_recipe (r : Recipe) :
    Rules (rowGraph r.b r.baseRows) (centre r) (semanticGraphFin r) := by
  rw [semanticGraphFin_eq_comap r (baseSymm r)]
  constructor
  · intro u x y
    erw [comap_adj, old_decode, old_decode]
    simpa only [semanticGraph, adj, oldAdj, ite_true] using within_spec x y
  · intro u v huv x y
    have hu : u.val < v.val := huv
    erw [comap_adj, old_decode, old_decode, base_edge, ← between_spec]
    change oldAdj r u x v y = true ↔ _
    by_cases he : baseAdj r u.val v.val = true <;> simp [oldAdj, hu, hu.ne, he]
  · intro i u x
    erw [comap_adj, extra_decode, old_decode, base_edge]
    change extraOldAdj r i u x = true ↔ _
    simp [extraOldAdj, Fin.ext_iff, centre]
  · intro i j
    erw [comap_adj, extra_decode, extra_decode]
    exact matching_spec i j

private theorem split_vertex (v : Fin (21 * b + z)) :
    (∃ (u : Fin b) (x : Fin 21), v = old z u x) ∨
    (∃ i : Fin z, v = extra b i) := by
  by_cases hv : v.val < 21 * b
  · left
    exact ⟨⟨v.val / 21, by omega⟩, ⟨v.val % 21, by omega⟩,
      Fin.ext (Nat.div_add_mod v.val 21).symm⟩
  · right
    exact ⟨⟨v.val - 21 * b, by omega⟩, Fin.ext (by simp only [extra]; omega)⟩

theorem Rules.unique {B : SimpleGraph (Fin b)} {c : Fin z → Fin b}
    {G H : SimpleGraph (Fin (21 * b + z))} (g : Rules B c G) (h : Rules B c H) : G = H := by
  ext v w
  rcases split_vertex v with ⟨u, x, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases split_vertex w with ⟨v, y, rfl⟩ | ⟨j, rfl⟩
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [g.between u v huv, h.between u v huv]
    · rw [g.within, h.within]
    · rw [adj_comm, g.between v u hvu, adj_comm (G := H), h.between v u hvu]
  · rw [adj_comm, g.closed, adj_comm (G := H), h.closed]
  · rw [g.closed, h.closed]
  · rw [g.matching, h.matching]

end CappedPaper
