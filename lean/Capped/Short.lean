import Capped.Independence

/-!
# Fewer than ten centres

Use the even-indexed cap vertices and the blocks at the other centres.
There are between one and four such blocks, except that for a single centre
we use its block alone. In these small cases the label chain gains six.
-/
namespace CappedTheory
open CappedSemantic CappedKernelRed SimpleGraph Finset

private def extras (z : Nat) : Finset (Fin z) :=
  univ.filter (fun i => 2 ≤ z ∧ i.val % 2 = 0)

private theorem sizes : ∀ z : Fin 10, 0 < z.val →
    1 ≤ (extras z.val)ᶜ.card ∧ (extras z.val)ᶜ.card ≤ 4 ∧
    (extras z.val)ᶜ.card + (extras z.val).card = z.val := by
  decide +kernel

private def labels : Nat → List (Nat × Nat)
  | 1 => [(0,0),(0,3),(0,6),(0,9),(0,12),(0,15),(0,18)]
  | 2 => [(0,0),(0,7),(1,2),(1,5),(1,8),(1,11),(1,17),(1,20)]
  | 3 => [(0,0),(0,7),(1,1),(1,15),(2,2),(2,5),(2,11),(2,17),(2,20)]
  | 4 => [(0,0),(0,7),(1,1),(1,15),(2,9),(2,16),(3,5),(3,11),(3,17),(3,20)]
  | _ => []

private def points (m : Nat) : Finset (Fin m × Fin 21) :=
  univ.filter fun p => (p.1.val, p.2.val) ∈ labels m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem point_spec : ∀ m : Fin 5, 1 ≤ m.val →
    (points m.val).card = m.val + 6 ∧
      ∀ p ∈ points m.val, ∀ q ∈ points m.val,
        (p.1 = q.1 → unitAdj p.2.val q.2.val = false) ∧
        (p.1 < q.1 → crossAdj p.2.val q.2.val = false) := by
  decide +kernel

private theorem unmatched {z : Nat} {c d : Fin z} (hc : c ∈ extras z) (hd : d ∈ extras z) :
    extraExtraAdj c.val d.val = false := by
  have ec := (mem_filter.mp hc).2.2
  have ed := (mem_filter.mp hd).2.2
  have hm : (c.val ^^^ d.val) % 2 = 0 := by
    rw [show 2 = 2^1 by rfl, Nat.xor_mod_two_pow]
    exact (congrArg₂ (· ^^^ ·) ec ed).trans (by decide)
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Nat.eq_of_beq_eq_true h] at hm
  contradiction

/-- With at most nine centres, every choice of independent centres
produces an independent set as large as the forbidden size. -/
theorem small_lower (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    (hc : CentresIndependent r) (hz : z r < 10) :
    z r + 6 ≤ (semanticGraph r hsym).indepNum := by
  let E := extras (z r)
  let B := Eᶜ.image (centre r)
  have hinj : Function.Injective (centre r) := by
    intro i j he
    exact by_contra fun h => (hc i j h).1 (congrArg Fin.val he)
  have hb : B.card = Eᶜ.card := card_image_of_injective _ hinj
  have hs : 1 ≤ B.card ∧ B.card ≤ 4 ∧ B.card + E.card = z r := by
    rw [hb]
    exact sizes ⟨z r, hz⟩ r.hz
  let u := B.orderEmbOfFin rfl
  have picked (i : Fin B.card) : ∃ c ∈ Eᶜ, centre r c = u i :=
    mem_image.mp (B.orderEmbOfFin_mem rfl i)
  have nonedge (i j : Fin B.card) :
      baseAdj r (u i).val (u j).val = false := by
    obtain ⟨c, _, he⟩ := picked i
    obtain ⟨d, _, he'⟩ := picked j
    rw [← he, ← he']
    by_cases e : c = d
    · simp [e, baseAdj]
    · exact (hc c d e).2
  let f : Fin B.card × Fin 21 ↪ Fin r.b × Fin 21 :=
    ⟨fun p => (u p.1, p.2), by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (u.injective h.1) h.2⟩
  let T := points B.card
  obtain ⟨hcard, hp⟩ := point_spec ⟨B.card, by omega⟩ hs.1
  have hold (p q : Fin B.card × Fin 21) (hp' : p ∈ T) (hq : q ∈ T) :
      oldAdj r (u p.1) p.2 (u q.1) q.2 = false := by
    rcases lt_trichotomy p.1 q.1 with hl | he | hg
    · have hu : (u p.1).val < (u q.1).val := u.strictMono hl
      simp [oldAdj, hu.ne, hu, nonedge, (hp p hp' q hq).2 hl]
    · simp [oldAdj, he, (hp p hp' q hq).1 he]
    · have hu : (u q.1).val < (u p.1).val := u.strictMono hg
      simp [oldAdj, hu.ne', hu.not_gt, nonedge, (hp q hq p hp').2 hg]
  have hmix (i : Fin B.card) (x : Fin 21) (c : Fin (z r)) (h : c ∈ E) :
      extraOldAdj r c (u i) x = false := by
    obtain ⟨d, hd, he⟩ := picked i
    have hne : d ≠ c := fun e => (mem_compl.mp hd) (e.symm ▸ h)
    rw [← he]
    obtain ⟨hdc, hbase⟩ := hc d c hne
    simp only [extraOldAdj, centre, hdc, hbase, decide_false, Bool.or_self]
  have hind : (semanticGraph r hsym).IsIndepSet (((T.map f).disjSum E : Finset _) : Set _) := by
    intro p hp' q hq _
    simp only [mem_coe, mem_disjSum, mem_map] at hp' hq
    rcases hp' with ⟨_, ⟨p, hp', rfl⟩, rfl⟩ | ⟨c, hc', rfl⟩ <;>
      rcases hq with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨d, hd, rfl⟩
    · exact Bool.eq_false_iff.mp (hold p q hp' hq)
    · exact Bool.eq_false_iff.mp (hmix p.1 p.2 d hd)
    · exact Bool.eq_false_iff.mp (hmix q.1 q.2 c hc')
    · exact Bool.eq_false_iff.mp (unmatched hc' hd)
  have h := hind.card_le_indepNum
  have ht : T.card = B.card + 6 := hcard
  rw [card_disjSum, card_map, ht] at h
  omega

end CappedTheory
