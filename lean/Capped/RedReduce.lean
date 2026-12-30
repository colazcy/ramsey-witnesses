import Capped.RedBlocks

/-! Reduce an eight-clique to eight old vertices in distinct blocks.
The open neighbourhood of a block is independent in the base. If two
vertices occur in the same block, removing them and the open neighbourhood
leaves a base clique, which has at most two vertices. -/

namespace CappedKernelRed
open CappedSemantic Finset

variable {r : Recipe} {S T : Finset (Point r)}

private def near (r : Recipe) (u : Fin r.b) (p : Point r) : Prop :=
  baseAdj r u.val p.1.val = true

private instance (u : Fin r.b) : DecidablePred (near r u) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

private theorem near_card (ht : TriangleFree r) (h : OldClique r S) (u : Fin r.b) :
    (S.filter (near r u)).card ≤ 3 := by
  apply independent_card (h.mono (filter_subset _ _))
  intro p hp q hq
  exact Bool.eq_false_iff.mpr fun hpq =>
    ht u p.1 q.1 (mem_filter.mp hp).2 hpq (mem_filter.mp hq).2

private theorem base_loop (r : Recipe) (u : Nat) : baseAdj r u u = false := by
  simp [baseAdj]

private theorem insert_independent {p : Point r} (h : IndependentBlocks r T)
    (hp : ∀ q ∈ T, baseAdj r p.1.val q.1.val = false) :
    IndependentBlocks r (insert p T) := by
  intro x hx y hy
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact base_loop _ _
  · exact hp y hy'
  · rw [CappedBaseChecks.base_symmetric]
    exact hp x hx'
  · exact h x hx' y hy'

private theorem repeated_impossible (ht : TriangleFree r) (h : OldClique r S)
    (hcard : S.card = 8) {p q : Point r} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (hu : p.1 = q.1) : False := by
  let F := S.filter (fun x => ¬ near r p.1 x)
  let W := (F.erase p).erase q
  have hn := near_card ht h p.1
  have hsum : (S.filter (near r p.1)).card + F.card = S.card :=
    card_filter_add_card_filter_not _
  have hpF : p ∈ F := mem_filter.mpr ⟨hp, by simp [near, base_loop]⟩
  have hqF : q ∈ F := mem_filter.mpr ⟨hq, by simp [near, hu, base_loop]⟩
  have hq' := mem_erase.mpr ⟨hpq.symm, hqF⟩
  have hw : 2 < W.card := by
    rw [show W = (F.erase p).erase q from rfl, card_erase_of_mem hq',
      card_erase_of_mem hpF]
    omega
  have facts (x : Point r) (hx : x ∈ W) :
      x ≠ q ∧ x ≠ p ∧ x ∈ S ∧ baseAdj r p.1.val x.1.val = false := by
    simpa [W, F, near] using hx
  have edge (x y : Point r) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
      baseAdj r x.1.val y.1.val = true := by
    obtain ⟨hxq, hxp, hxS, hpx⟩ := facts x hx
    obtain ⟨hyq, hyp, hyS, hpy⟩ := facts y hy
    by_contra! hxy
    have hi : IndependentBlocks r {p, q, x, y} := by
      apply insert_independent
      · apply insert_independent
        · apply insert_independent
          · simp [IndependentBlocks, base_loop]
          · simpa using hxy
        · simp [← hu, hpx, hpy]
      · simp [← hu, base_loop, hpx, hpy]
    have sub : ({p, q, x, y} : Finset (Point r)) ⊆ S := by
      exact insert_subset hp (insert_subset hq (insert_subset hxS (singleton_subset_iff.mpr hyS)))
    have hle := independent_card (h.mono sub) hi
    simp [hpq, hxp.symm, hyp.symm, hxq.symm, hyq.symm, hne] at hle
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp hw
  exact ht x.1 y.1 z.1 (edge x y hx hy hxy) (edge y z hy hz hyz) (edge x z hx hz hxz)

private theorem old_impossible (ht : TriangleFree r) (hs : NoSingletons r)
    (h : OldClique r S) (hcard : S.card = 8) : False := by
  obtain ⟨f, hm, hj, ho⟩ := ordered_points hcard.ge
  have hstrict : StrictMono (fun i => (f i).1) := by
    intro i j hij
    have hne : (f i).1 ≠ (f j).1 :=
      fun he => repeated_impossible ht h hcard (hm i) (hm j) (hj.ne hij.ne) he
    exact lt_of_le_of_ne (ho hij.le) hne
  apply hs (fun i => (f i).1) (fun i => (f i).2) hstrict
  intro i j hij
  have hp := h _ (hm i) _ (hm j) (hj.ne hij.ne)
  have hl : (f i).1.val < (f j).1.val := hstrict hij
  simpa [oldAdj, hl, hl.ne] using hp

/-! The extra vertices form a matching. One extra confines the old
points to its centre and the open neighbourhood. A second extra also
excludes the first centre. -/

private theorem matching_card {E : Finset (Fin (z r))}
    (he : ∀ c ∈ E, ∀ d ∈ E, c ≠ d → extraExtraAdj c.val d.val = true) :
    E.card ≤ 2 := by
  by_contra! h
  obtain ⟨c, hc, d, hd, e, he', hcd, hce, hde⟩ := two_lt_card.mp h
  have hd' : c.val ^^^ d.val = 1 := Nat.eq_of_beq_eq_true (he _ hc _ hd hcd)
  have he'' : c.val ^^^ e.val = 1 := Nat.eq_of_beq_eq_true (he _ hc _ he' hce)
  apply hde
  apply Fin.ext
  have hxor := congrArg (fun x => c.val ^^^ x) (hd'.trans he''.symm)
  simpa using hxor

private def centre (r : Recipe) (c : Fin (z r)) : Fin r.b :=
  ⟨r.centres[c.val]!, by
    have hc : c.val < r.centres.length := by rw [r.hcentres]; exact c.isLt
    rw [getElem!_pos r.centres c.val hc]
    exact of_decide_eq_true (List.all_eq_true.mp r.hcentresBound _ (List.getElem_mem hc))⟩

private theorem extra_impossible (ht : TriangleFree r) (hc : CentresIndependent r)
    {E : Finset (Fin (z r))} (h : OldClique r S) (hne : E.Nonempty) (hsize : E.card ≤ 2)
    (hcard : S.card + E.card = 8)
    (hedge : ∀ p ∈ S, ∀ c ∈ E, extraOldAdj r c p.1 p.2 = true) : False := by
  obtain ⟨c, hcm⟩ := hne
  let u := centre r c
  let F := S.filter (fun x => ¬ near r u x)
  have hn := near_card ht h u
  have hsum : (S.filter (near r u)).card + F.card = S.card :=
    card_filter_add_card_filter_not _
  have heq (p : Point r) (hp : p ∈ F) : p.1.val = u.val := by
    obtain ⟨hm, hfar⟩ := mem_filter.mp hp
    have hp' := hedge p hm c hcm
    unfold extraOldAdj at hp'
    rcases Bool.or_eq_true_iff.mp hp' with hpc | hpc
    · exact of_decide_eq_true hpc
    · apply (hfar _).elim
      unfold near
      rw [CappedBaseChecks.base_symmetric]
      exact hpc
  have hle : F.card ≤ 3 := by
    apply independent_card (h.mono (filter_subset _ _))
    intro p hp q hq
    rw [heq p hp, heq q hq, base_loop]
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < F.card by omega)
  have hall (d : Fin (z r)) (hd : d ∈ E) : c = d := by
    by_contra hcd
    obtain ⟨hneq, hbase⟩ := hc c d hcd
    have hed := hedge p (mem_filter.mp hp).1 d hd
    have hp' : p.1.val = r.centres[c.val]! := heq p hp
    simp only [extraOldAdj, hp', hneq, hbase, decide_false, Bool.or_self,
      Bool.false_eq_true] at hed
  have : E.card ≤ 1 := card_le_one.mpr fun x hx y hy => (hall x hx).symm.trans (hall y hy)
  omega

theorem red_of_singletons {r : Recipe} (ht : TriangleFree r) (hc : CentresIndependent r)
    (hs : NoSingletons r) (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b →
      baseAdj r u v = baseAdj r v u) : (semanticGraph r hsym).CliqueFree 8 := by
  intro K hK
  have hcard : K.toLeft.card + K.toRight.card = 8 :=
    card_toLeft_add_card_toRight.trans hK.card_eq
  have h : OldClique r K.toLeft := by
    intro p hp q hq hpq
    exact hK.isClique (mem_toLeft.mp hp) (mem_toLeft.mp hq)
      (fun he => hpq (Sum.inl.inj he))
  rcases K.toRight.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, card_empty, Nat.add_zero] at hcard
    exact old_impossible ht hs h hcard
  · apply extra_impossible ht hc h hne _ hcard
    · intro p hp c hh
      exact hK.isClique (mem_toLeft.mp hp) (mem_toRight.mp hh) (by simp)
    · apply matching_card (r := r)
      intro c hc' d hd hcd
      exact hK.isClique (mem_toRight.mp hc') (mem_toRight.mp hd)
        (fun he => hcd (Sum.inr.inj he))

end CappedKernelRed
