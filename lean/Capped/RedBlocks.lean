import Capped.RedDefs

/-! A clique on pairwise nonadjacent base blocks has at most three
vertices. Sort four candidates by block, subtract the first label, and
check the two possible edge templates for each pair. -/

namespace CappedKernelRed
open CappedSemantic Finset

abbrev Point (r : Recipe) := Fin r.b × Fin 21

def OldClique (r : Recipe) (S : Finset (Point r)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → oldAdj r p.1 p.2 q.1 q.2 = true

def IndependentBlocks (r : Recipe) (S : Finset (Point r)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, baseAdj r p.1.val q.1.val = false

variable {r : Recipe} {S T : Finset (Point r)}

theorem OldClique.mono (h : OldClique r S) (hTS : T ⊆ S) : OldClique r T :=
  fun p hp q hq => h p (hTS hp) q (hTS hq)

theorem ordered_points {k : Nat} (hk : k ≤ S.card) :
    ∃ f : Fin k → Point r, (∀ i, f i ∈ S) ∧ Function.Injective f ∧
      Monotone (fun i => (f i).1.val) := by
  let code := fun p : Point r => 21 * p.1.val + p.2.val
  have hinj : Function.Injective code := by
    intro p q heq
    unfold code at heq
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hcard : k ≤ (S.image code).card := by
    rwa [card_image_of_injective S hinj]
  let e := (S.image code).orderEmbOfCardLe hcard
  have hmem (i : Fin k) : ∃ p ∈ S, code p = e i :=
    mem_image.mp (orderEmbOfCardLe_mem _ hcard i)
  choose f hf he using hmem
  refine ⟨f, hf, ?_, ?_⟩
  · intro i j h
    apply e.injective
    rw [← he i, ← he j, h]
  · intro i j hij
    have h := e.monotone hij
    rw [← he i, ← he j] at h
    unfold code at h
    change (f i).1.val ≤ (f j).1.val
    omega

private def edge (same : Bool) (x y : Fin 21) : Bool :=
  cond same (unitAdj x.val y.val) (crossAdj x.val y.val)

private def shift (x y : Fin 21) : Fin 21 :=
  ⟨(y.val + 21 - x.val) % 21, by omega⟩

set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

private theorem translate : ∀ (x y z : Fin 21) (a : Bool),
    edge a (shift x y) (shift x z) = edge a y z := by
  decide +kernel

/- The booleans indicate equality of consecutive blocks. Quantifying in
prefix order lets the kernel discard impossible prefixes immediately. -/
private theorem no_four :
    ∀ (a : Bool) (x : Fin 21), edge a 0 x = true →
    ∀ (b : Bool) (y : Fin 21), edge (a && b) 0 y = true → edge b x y = true →
    ∀ (c : Bool) (z : Fin 21), edge (a && b && c) 0 z = true →
      edge (b && c) x z = true → edge c y z = true → False := by
  decide +kernel

private theorem eq_chain {i j k : Nat} (h : i ≤ j) (h' : j ≤ k) :
    decide (i = k) = (decide (i = j) && decide (j = k)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true_iff]
  simp only [decide_eq_true_eq]
  omega

theorem independent_card (h : OldClique r S) (hi : IndependentBlocks r S) :
    S.card ≤ 3 := by
  by_contra! hbig
  obtain ⟨f, hm, hj, ho⟩ := ordered_points (show 4 ≤ S.card by omega)
  let u := fun i => (f i).1.val
  let x := fun i => (f i).2
  have hshift : shift (x 0) (x 0) = 0 := by
    apply Fin.ext
    simp [shift]
  have he (i j : Fin 4) (hij : i < j) :
      edge (decide (u i = u j)) (shift (x 0) (x i)) (shift (x 0) (x j)) = true := by
    rw [translate]
    have hp := h _ (hm i) _ (hm j) (hj.ne hij.ne)
    have hn := hi _ (hm i) _ (hm j)
    rcases (ho hij.le).eq_or_lt with hl | hl
    · simpa only [u, x, edge, oldAdj, hl, decide_true, Bool.cond_true,
        ite_true] using hp
    · simpa [u, x, edge, oldAdj, hl.ne, hl, hn] using hp
  have h01 := he 0 1 (by decide)
  have h02 := he 0 2 (by decide)
  have h03 := he 0 3 (by decide)
  have h13 := he 1 3 (by decide)
  have h₁ : u 0 ≤ u 1 := ho (by decide)
  have h₂ : u 1 ≤ u 2 := ho (by decide)
  have h₃ : u 2 ≤ u 3 := ho (by decide)
  rw [hshift] at h01
  rw [hshift, eq_chain h₁ h₂] at h02
  rw [hshift, eq_chain (h₁.trans h₂) h₃, eq_chain h₁ h₂] at h03
  rw [eq_chain h₂ h₃] at h13
  exact no_four _ _ h01 _ _ h02 (he 1 2 (by decide)) _ _ h03 h13 (he 2 3 (by decide))

end CappedKernelRed
