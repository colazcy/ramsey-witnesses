import Capped.BlockExtraction

/- Exact score form of the generic option-list induction. -/

namespace Capped21

lemma chain_extend_options_exact {h f score : Nat} (hr : Chain h f score)
    (xs : List (Nat × Nat))
    (hopt : ∀ p ∈ xs, p ∈ options) (hadm : Admissible f xs) :
    ∃ f', Chain (h + xs.length) f'
      (score + (xs.map (fun p => pop21 p.1)).sum) := by
  induction xs generalizing h f score with
  | nil =>
      refine ⟨f, ?_⟩
      simpa using hr
  | cons p ps ih =>
      rcases hadm with ⟨hdis, hrest⟩
      have hs : Chain (h + 1) (f ||| p.2) (score + pop21 p.1) :=
        Chain.step hr (hopt p (by simp)) hdis
      obtain ⟨f', hchain⟩ := ih (h := h + 1) (f := f ||| p.2)
        (score := score + pop21 p.1) hs
        (by intro q hq; exact hopt q (by simp [hq])) hrest
      refine ⟨f', ?_⟩
      simpa [List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchain

end Capped21

namespace CappedBlueSemanticFull
open Capped21 Witness CappedSemantic CappedQuotientSemantic CappedQuotientProjection
  SimpleGraph

structure ChainCertificate {r : CappedSemantic.Recipe}
    (S : Finset (CappedSemantic.Vertex r.b (CappedSemantic.z r))) where
  m : Nat
  k : Nat
  f : Nat
  score : Nat
  hk : k = (CappedQuotientProjection.extraPart S).card
  hmk : m + k = (S.image (CappedQuotientProjection.qIndexFin r)).card
  hcard : S.card = score + k
  chain : Chain m f score

end CappedBlueSemanticFull

/- Construct the DP chain certificate from an arbitrary semantic independent set. -/

namespace CappedChainExtraction
open Capped21 CappedSemantic CappedRecipes CappedQuotientProjection
  CappedQuotientSemantic CappedBlockExtraction SimpleGraph Finset

def occupiedBlocks {r : Recipe} (S : Finset (Vertex r.b (z r))) : Finset (Fin r.b) :=
  Finset.univ.filter (fun u => (blockSlice S u).Nonempty)

def orderedBlocks {r : Recipe} (S : Finset (Vertex r.b (z r))) : List (Fin r.b) :=
  (occupiedBlocks S).sort (· ≤ ·)

def blockPairs {r : Recipe} (S : Finset (Vertex r.b (z r))) : List (Nat × Nat) :=
  (orderedBlocks S).map (fun u => (blockMask S u, optionBan (blockMask S u)))

def blockImage {r : Recipe} (S : Finset (Vertex r.b (z r))) (u : Fin r.b) :
    Finset (Vertex r.b (z r)) :=
  (blockSlice S u).image (fun x => (Sum.inl (u, x) : Vertex r.b (z r)))

lemma mem_occupiedBlocks {r : Recipe} {S : Finset (Vertex r.b (z r))} {u : Fin r.b} :
    u ∈ occupiedBlocks S ↔ (blockSlice S u).Nonempty := by
  simp [occupiedBlocks]

lemma orderedBlocks_pairwise {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    List.Pairwise (· ≤ ·) (orderedBlocks S) := by
  exact Finset.pairwise_sort _ _

lemma orderedBlocks_nodup {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    (orderedBlocks S).Nodup := by
  exact Finset.sort_nodup _ _

lemma pairwise_lt_of_le_nodup {α : Type*} [LinearOrder α] :
    ∀ (xs : List α), List.Pairwise (· ≤ ·) xs → xs.Nodup →
      List.Pairwise (· < ·) xs := by
  intro xs
  induction xs with
  | nil => intro _ _; simp
  | cons x xs ih =>
      intro hp hn
      rcases List.pairwise_cons.mp hp with ⟨hhead, htail⟩
      rcases List.nodup_cons.mp hn with ⟨hneq, hnodup⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih htail hnodup⟩
      intro y hy
      have hxy := hhead y hy
      have hne : x ≠ y := by
        intro he
        exact hneq (he ▸ hy)
      exact lt_of_le_of_ne hxy hne

lemma orderedBlocks_strict {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    List.Pairwise (· < ·) (orderedBlocks S) := by
  exact pairwise_lt_of_le_nodup _ (orderedBlocks_pairwise S) (orderedBlocks_nodup S)

lemma blockImage_card {r : Recipe} (S : Finset (Vertex r.b (z r))) (u : Fin r.b) :
    (blockImage S u).card = (blockSlice S u).card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  exact Fin.ext (by simpa using congrArg (fun p : Vertex r.b (z r) =>
    match p with | Sum.inl q => q.2.val | Sum.inr _ => 999) he)

lemma oldPart_biUnion {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    oldPart S = (occupiedBlocks S).biUnion (blockImage S) := by
  classical
  ext a
  cases a with
  | inl p =>
      constructor
      · intro ha
        have hmem : p.2 ∈ blockSlice S p.1 := mem_blockSlice.mpr (by
          simpa [oldPart] using ha)
        have hu : p.1 ∈ occupiedBlocks S := (mem_occupiedBlocks).2 ⟨p.2, hmem⟩
        apply Finset.mem_biUnion.mpr
        refine ⟨p.1, hu, ?_⟩
        exact Finset.mem_image.mpr ⟨p.2, hmem, rfl⟩
      · intro ha
        obtain ⟨u, hu, ha⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp ha
        rw [← hxe]
        have hsx : (Sum.inl (u, x) : Vertex r.b (z r)) ∈ S := mem_blockSlice.mp hx
        exact Finset.mem_filter.mpr ⟨hsx, by simp⟩
  | inr c =>
      simp [oldPart, blockImage]

lemma oldPart_card_eq_sum_blocks {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    (oldPart S).card = (∑ u ∈ occupiedBlocks S, pop21 (blockMask S u)) := by
  rw [oldPart_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    calc
      (blockImage S u).card = (blockSlice S u).card := blockImage_card S u
      _ = pop21 (blockMask S u) := by
        simpa [blockMask] using
          (CappedMaskFinset.pop21_maskOfFinset (blockSlice S u)).symm
  · intro u hu v hv huv
    change Disjoint (blockImage S u) (blockImage S v)
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp hb
    have hp : (u, x) = (v, y) := by
      exact Sum.inl.inj (hxa.trans hya.symm)
    have hfirst := congrArg Prod.fst hp
    exact huv (Fin.ext (congrArg Fin.val hfirst))

lemma orderedBlocks_sum_pairs {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    ((orderedBlocks S).map (fun u => pop21 (blockMask S u))).sum = (oldPart S).card := by
  have hsort := Finset.sort_nodup (occupiedBlocks S) (· ≤ ·)
  have hsum := List.sum_toFinset (fun u : Fin r.b => pop21 (blockMask S u)) hsort
  rw [Finset.sort_toFinset] at hsum
  have hsum' : ((orderedBlocks S).map (fun u => pop21 (blockMask S u))).sum =
      (∑ u ∈ occupiedBlocks S, pop21 (blockMask S u)) := by
    simpa [orderedBlocks] using hsum.symm
  have hmain : ((orderedBlocks S).map (fun u => pop21 (blockMask S u))).sum =
      (oldPart S).card := by
    rw [hsum', oldPart_card_eq_sum_blocks]
  exact hmain

lemma blockPair_mem_options {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r))))
    {u : Fin r.b} (_hu : u ∈ occupiedBlocks S) :
    (blockMask S u, optionBan (blockMask S u)) ∈ options := by
  apply options_complete_mem (CappedMaskFinset.maskOfFinset_lt (blockSlice S u))
  exact block_validOption hsym hS

lemma optionBan_and_eq_zero_of_safe {u v : Nat}
    (hsafe : ∀ i, i < 21 → Capped21.bit u i = true → outgoingMask i &&& v = 0) :
    optionBan u &&& v = 0 := by
  unfold optionBan
  let F : Nat → Nat → Nat := fun m i =>
    if Capped21.bit u i then m ||| outgoingMask i else m
  have hfold : ∀ (xs : List Nat) (a : Nat),
      (∀ i ∈ xs, Capped21.bit u i = true → outgoingMask i &&& v = 0) →
      (xs.foldl F a) &&& v = a &&& v := by
    intro xs
    induction xs with
    | nil => intro a _; simp
    | cons i is ih =>
      intro a hall
      simp only [List.foldl]
      rw [ih]
      · by_cases hb : Capped21.bit u i = true
        · have hzero := hall i (by simp) hb
          simp [F, hb, Nat.and_or_distrib_right, hzero]
        · simp [F, hb]
      · intro j hj hb
        exact hall j (by simp [hj]) hb
  have h := hfold (List.range 21) 0 (by
    intro i hi hb
    exact hsafe i (by simpa [List.mem_range] using hi) hb)
  simpa [F] using h

lemma block_cross_free {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r))))
    {u v : Fin r.b} (huv : u < v)
    (_hu : u ∈ occupiedBlocks S) (_hv : v ∈ occupiedBlocks S) :
    (List.range 21).all (fun i =>
      (List.range 21).all (fun j =>
        if Capped21.bit (blockMask S u) i && Capped21.bit (blockMask S v) j then
          !crossAdj i j else true)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  by_cases hbits : Capped21.bit (blockMask S u) i && Capped21.bit (blockMask S v) j
  · have hbi : Capped21.bit (blockMask S u) i = true := by
      by_contra h
      simp [h] at hbits
    have hbj : Capped21.bit (blockMask S v) j = true := by
      by_contra h
      simp [h] at hbits
    have hi' : i < 21 := by simpa [List.mem_range] using hi
    have hj' : j < 21 := by simpa [List.mem_range] using hj
    have hmi : (Sum.inl (u, (⟨i, hi'⟩ : Fin 21)) : Vertex r.b (z r)) ∈ S := by
      have hx : (⟨i, hi'⟩ : Fin 21) ∈ blockSlice S u := by
        rw [← CappedMaskFinset.maskOfFinset_bit]
        exact hbi
      exact mem_blockSlice.mp hx
    have hmj : (Sum.inl (v, (⟨j, hj'⟩ : Fin 21)) : Vertex r.b (z r)) ∈ S := by
      have hx : (⟨j, hj'⟩ : Fin 21) ∈ blockSlice S v := by
        rw [← CappedMaskFinset.maskOfFinset_bit]
        exact hbj
      exact mem_blockSlice.mp hx
    have hne : (Sum.inl (u, (⟨i, hi'⟩ : Fin 21)) : Vertex r.b (z r)) ≠
        Sum.inl (v, (⟨j, hj'⟩ : Fin 21)) := by
      intro he
      have hp := Sum.inl.inj he
      have hfirst := congrArg Prod.fst hp
      have huv' : u.val = v.val := congrArg Fin.val hfirst
      omega
    have hn := hS (by simpa using hmi) (by simpa using hmj) hne
    rw [compl_adj] at hn
    have hcross : crossAdj i j ≠ true := by
      intro hc
      apply hn.2
      by_cases hb : baseAdj r u.val v.val = true
      · simp [semanticGraph, adj, oldAdj, Nat.ne_of_lt huv, huv, hb]
      · simp [semanticGraph, adj, oldAdj, Nat.ne_of_lt huv, huv, hb, hc]
    have : crossAdj i j = false := by simpa using hcross
    simp [this]
  · simp [hbits]

lemma block_ban_disjoint {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r))))
    {u v : Fin r.b} (huv : u < v)
    (hu : u ∈ occupiedBlocks S) (hv : v ∈ occupiedBlocks S) :
    optionBan (blockMask S u) &&& blockMask S v = 0 := by
  have hopu := blockPair_mem_options hsym hS hu
  have hopv := blockPair_mem_options hsym hS hv
  have hs := option_cross_safe hopu hopv (block_cross_free hsym hS huv hu hv)
  apply optionBan_and_eq_zero_of_safe
  intro i hi hbi
  have hi' := List.all_eq_true.mp hs i (by simp [List.mem_range, hi])
  simp [hbi] at hi'
  exact hi'

lemma admissible_blockPairs {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r)))) :
    Admissible 0 (blockPairs S) := by
  have hocc : ∀ u ∈ orderedBlocks S, u ∈ occupiedBlocks S := by
    intro u hu
    exact (Finset.mem_sort (· ≤ ·)).1 hu
  have hpair := orderedBlocks_strict S
  have aux : ∀ (us : List (Fin r.b)) (f : Nat), List.Pairwise (· < ·) us →
      (∀ u ∈ us, u ∈ occupiedBlocks S) →
      (∀ u ∈ us, blockMask S u &&& f = 0) →
      Admissible f (us.map (fun u => (blockMask S u, optionBan (blockMask S u)))) := by
    intro us
    induction us with
    | nil => intro f _ _ _; simp [Admissible]
    | cons u us ih =>
      intro f hp hmem hdis
      rcases List.pairwise_cons.mp hp with ⟨hhead, htail⟩
      have hu : u ∈ occupiedBlocks S := hmem u (by simp)
      have hmemtail : ∀ v ∈ us, v ∈ occupiedBlocks S := by
        intro v hv
        exact hmem v (by simp [hv])
      simp only [List.map_cons]
      refine ⟨hdis u (by simp), ?_⟩
      apply ih (f := f ||| optionBan (blockMask S u)) htail hmemtail
      intro v hv
      rw [Nat.and_or_distrib_left]
      simp only [hdis v (by simp [hv])]
      have huv := hhead v hv
      rw [Nat.and_comm]
      simpa using block_ban_disjoint hsym hS huv hu (hmemtail v hv)

  apply aux (orderedBlocks S) 0 hpair hocc
  · simp

def oldRep {r : Recipe} (u : Fin r.b) : Fin (r.b + z r) :=
  qIndexFin r (Sum.inl (u, (0 : Fin 21)))

lemma oldPart_image_eq_occupied {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    (oldPart S).image (qIndexFin r) =
      (occupiedBlocks S).image (oldRep (r := r)) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    cases a with
    | inl p =>
        have hpS : Sum.inl p ∈ S := (Finset.mem_filter.mp ha).1
        have hu : p.1 ∈ occupiedBlocks S := by
          apply (mem_occupiedBlocks).2
          refine ⟨p.2, ?_⟩
          exact mem_blockSlice.mpr hpS
        apply Finset.mem_image.mpr
        refine ⟨p.1, hu, ?_⟩
        simp [oldRep, qIndexFin]
    | inr c => simp [oldPart] at ha
  · intro hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x, hx⟩ := (mem_occupiedBlocks.mp hu)
    have hxu : Sum.inl (u, x) ∈ S := mem_blockSlice.mp hx
    apply Finset.mem_image.mpr
    refine ⟨Sum.inl (u, x), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hxu, by simp⟩
    · simp [oldRep, qIndexFin]

lemma oldPart_image_card_eq_occupied {r : Recipe} (S : Finset (Vertex r.b (z r))) :
    ((oldPart S).image (qIndexFin r)).card = (occupiedBlocks S).card := by
  rw [oldPart_image_eq_occupied]
  apply Finset.card_image_iff.mpr
  intro u hu v hv huv
  apply Fin.ext
  simpa [oldRep, qIndexFin] using congrArg Fin.val huv

noncomputable def chainCertificate_of_independent {r : Recipe}
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b → baseAdj r u v = baseAdj r v u)
    {S : Finset (Vertex r.b (z r))}
    (hS : (semanticGraph r hsym)ᶜ.IsClique (S : Set (Vertex r.b (z r)))) :
    CappedBlueSemanticFull.ChainCertificate S := by
  let xs := blockPairs S
  have hadm : Admissible 0 xs := by
    simpa [xs] using admissible_blockPairs hsym hS
  have hopt : ∀ p ∈ xs, p ∈ options := by
    intro p hp
    change p ∈ (orderedBlocks S).map
      (fun u => (blockMask S u, optionBan (blockMask S u))) at hp
    obtain ⟨u, hu, hpu⟩ := List.mem_map.mp hp
    subst p
    exact blockPair_mem_options hsym hS ((Finset.mem_sort (· ≤ ·)).1 hu)
  let ex := chain_extend_options_exact (Chain.zero) xs hopt hadm
  let f := Classical.choose ex
  have hchain := Classical.choose_spec ex
  have hchain' : Chain (orderedBlocks S).length f (oldPart S).card := by
    have hchain0 : Chain (0 + xs.length) f
        (0 + (xs.map (fun p => pop21 p.1)).sum) := by
      simpa [f] using hchain
    simpa [xs, blockPairs, Function.comp_def, Nat.zero_add, orderedBlocks_sum_pairs] using hchain0
  refine {
    m := (orderedBlocks S).length,
    k := (extraPart S).card,
    f := f,
    score := (oldPart S).card,
    hk := rfl,
    hmk := ?_,
    hcard := ?_,
    chain := hchain' }
  · rw [quotient_image_card_eq_add, oldPart_image_card_eq_occupied,
      card_image_qIndexFin_extraPart]
    simp [orderedBlocks]
  · rw [card_oldPart_add_extraPart]

end CappedChainExtraction
