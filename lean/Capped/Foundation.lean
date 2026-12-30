module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FinCases

/-!
# Ramsey numbers and the lower-triangular graph encoding

Adapted from the SmallRamsey files Ramsey, RamseySmall, RamseySearch,
RamseyTable and RamseyWitness by Mayank Kejriwal. See SMALL_RAMSEY_LICENSE.
The existence proof ensures the infimum below is taken over a nonempty set.
-/
@[expose] public section
open SimpleGraph Finset

/-- `RamseyProp s t n`: every red/blue colouring of the complete graph on `n`
vertices contains a red clique of size `s` or a blue clique of size `t`. -/
def RamseyProp (s t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t

/-- The Ramsey number `R(s,t)`: the least `n` for which `RamseyProp s t n`
holds. -/
noncomputable def ramsey (s t : ℕ) : ℕ := sInf {n | RamseyProp s t n}

/-- If the property holds for `m` vertices it holds for any larger number `n`:
just look at the first `m` of the `n` vertices. -/
lemma RamseyProp.mono {s t m n : ℕ} (h : RamseyProp s t m) (hmn : m ≤ n) :
    RamseyProp s t n := by
  intro G
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  rcases h (G.comap f) with h1 | h1
  · left
    exact fun hG => h1 (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)
  · right
    refine fun hG => h1 (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
    intro a b hab
    simpa [compl_adj] using hab

/-- Swapping the two colours. -/
lemma RamseyProp.symm {s t n : ℕ} (h : RamseyProp s t n) : RamseyProp t s n := by
  intro G
  have := h Gᶜ
  rw [compl_compl] at this
  exact this.symm

/-- A red clique among some of the vertices is a red clique. -/
lemma not_cliqueFree_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f).CliqueFree k) : ¬ G.CliqueFree k :=
  fun hG => h (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)

/-- A blue clique among some of the vertices is a blue clique. -/
lemma not_cliqueFree_compl_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f)ᶜ.CliqueFree k) : ¬ Gᶜ.CliqueFree k := by
  refine fun hG => h (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
  intro a b hab
  simpa [compl_adj] using hab

/-- The Ramsey property transfers from `Fin n` to any vertex set with at
least `n` elements. -/
lemma RamseyProp.of_card {s t n : ℕ} (h : RamseyProp s t n) {V : Type*} [Fintype V]
    (hV : n ≤ Fintype.card V) (G : SimpleGraph V) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t := by
  obtain ⟨f⟩ : Nonempty (Fin n ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  rcases h (G.comap f) with h1 | h1
  · exact Or.inl (not_cliqueFree_of_comap f G h1)
  · exact Or.inr (not_cliqueFree_compl_of_comap f G h1)

/-- If all the vertices in the image of `f` are red neighbours of `v`, a red
`k`-clique among them extends, by adding `v`, to a red `(k+1)`-clique. -/
lemma not_cliqueFree_succ_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) (v : V)
    (hf : ∀ w, G.Adj v (f w)) {k : ℕ} (h : ¬ (G.comap f).CliqueFree k) :
    ¬ G.CliqueFree (k + 1) := by
  classical
  unfold CliqueFree at h ⊢
  push Not at h ⊢
  obtain ⟨S, hS⟩ := h
  refine ⟨insert v (S.map f), IsNClique.insert ?_ ?_⟩
  · rw [isNClique_iff]
    refine ⟨?_, by rw [card_map]; exact hS.card_eq⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact hS.isClique hx' hy' (fun e => hxy (by rw [e]))
  · intro b hb
    obtain ⟨w, -, rfl⟩ := mem_map.1 hb
    exact hf w

/-- **The key step (red version).** Suppose `a` vertices force a red
`s`-clique or a blue `t`-clique. If a vertex `v` has at least `a` red
neighbours, then the whole graph has a red `(s+1)`-clique or a blue
`t`-clique: look only at the red neighbours of `v`. -/
lemma step_red {V : Type*} (G : SimpleGraph V) {s t a : ℕ} (ha : RamseyProp s t a)
    (v : V) [Fintype (G.neighborSet v)] (hv : a ≤ G.degree v) :
    ¬ G.CliqueFree (s + 1) ∨ ¬ Gᶜ.CliqueFree t := by
  -- `f` is the inclusion of the red neighbours of `v` into `V`
  let f : {x // x ∈ G.neighborFinset v} ↪ V := Function.Embedding.subtype _
  have hcard : a ≤ Fintype.card {x // x ∈ G.neighborFinset v} := by
    rw [Fintype.card_coe]; exact hv
  rcases ha.of_card hcard (G.comap f) with h1 | h1
  · left
    exact not_cliqueFree_succ_of_comap f G v
      (fun w => (mem_neighborFinset G v w.1).1 w.2) h1
  · right
    exact not_cliqueFree_compl_of_comap f G h1

/-- **The key step (blue version)**: the same with the colours swapped. -/
lemma step_blue {V : Type*} (G : SimpleGraph V) {s t b : ℕ} (hb : RamseyProp s t b)
    (v : V) [Fintype (Gᶜ.neighborSet v)] (hv : b ≤ Gᶜ.degree v) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree (t + 1) := by
  have := step_red Gᶜ hb.symm v hv
  rw [compl_compl] at this
  exact this.symm

/-- **The basic recurrence**, `R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t)`.
A vertex among `a + b` has `a + b - 1` others, so it has at least `a` red
neighbours or at least `b` blue ones. -/
theorem RamseyProp.add {s t a b : ℕ} (ha : RamseyProp s (t + 1) a)
    (hb : RamseyProp (s + 1) t b) (hpos : 0 < a + b) :
    RamseyProp (s + 1) (t + 1) (a + b) := by
  intro G
  classical
  let v : Fin (a + b) := ⟨0, hpos⟩
  have hdeg : Gᶜ.degree v = a + b - 1 - G.degree v := by simpa using G.degree_compl v
  have hlt : G.degree v < a + b := by simpa using G.degree_lt_card_verts v
  have hcases : a ≤ G.degree v ∨ b ≤ Gᶜ.degree v := by omega
  rcases hcases with h | h
  · exact step_red G ha v h
  · exact step_blue G hb v h

/-- **Ramsey's theorem** (two colours): for all `s`, `t` some `n` works. -/
theorem ramseyProp_exists : ∀ s t, ∃ n, RamseyProp s t n := by
  intro s
  induction s with
  | zero => exact fun t => ⟨0, fun G => Or.inl not_cliqueFree_zero⟩
  | succ s ih =>
    intro t
    induction t with
    | zero => exact ⟨0, fun G => Or.inr not_cliqueFree_zero⟩
    | succ t iht =>
      obtain ⟨a, ha⟩ := ih (t + 1)
      obtain ⟨b, hb⟩ := iht
      exact ⟨a + 1 + b, (ha.mono (Nat.le_succ a)).add hb (by omega)⟩

/-- A colouring on `n` vertices with no red `s`-clique and no blue `t`-clique
shows `R(s,t) > n`. -/
theorem lt_ramsey {s t n : ℕ} (h : ¬ RamseyProp s t n) : n < ramsey s t := by
  by_contra hle
  have hne : Set.Nonempty {n | RamseyProp s t n} := ramseyProp_exists s t
  have hmem : RamseyProp s t (ramsey s t) := Nat.sInf_mem hne
  exact h (hmem.mono (by omega))

namespace Witness

/-- Row `i` of the encoding (0 if the list is too short). -/
def row (l : List ℕ) (i : ℕ) : ℕ :=
  (List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih i => Nat.casesOn (motive := fun _ => ℕ) i a (fun j => ih j)) l : ℕ → ℕ) i

lemma bit_eq (P j : ℕ) : (P >>> j) % 2 = if P.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ j) with h | h <;> simp [h]

/-- The graph on `Fin n` encoded by `rows`: `i` and `j` are adjacent when the
larger of the two has the smaller as a set bit. -/
def rowGraph (n : ℕ) (rows : List ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (row rows (max i.val j.val)).testBit (min i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Witness
