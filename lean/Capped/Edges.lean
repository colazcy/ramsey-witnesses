import Capped.Graph6
import Capped.MatrixData

/-!
# Edge counts of the five labelled graphs

An unordered edge has exactly one representative in the strict lower
triangle. To count the bits with kernel arithmetic, collect the bits in
each row by position modulo eleven, then reduce modulo 2^11 - 1.
-/
namespace CappedKernelFive
open SimpleGraph Witness CappedMatrixData CappedGraph6 Finset

private lemma count_ofFn {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (List.ofFn fun i => decide (p i)).count true = #(univ.filter p) := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange _).filter _), List.toFinset_filter]
  simp

theorem edgeFinset_card_triangle {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card = (triangle G).count true := by
  let col (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val, lt_trans j.isLt i.isLt⟩
  let rowEdges (i : Fin n) := univ.filter (fun j : Fin i.val => G.Adj i (col i j))
  rw [triangle, List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  trans #(univ.sigma rowEdges)
  · symm
    refine card_bij (fun x _ => s(x.1, col x.1 x.2)) ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simpa [rowEdges] using h
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      change s(i, col i j) = s(k, col k l) at h
      rcases Sym2.eq_iff.mp h with ⟨rfl,h⟩ | ⟨h,h'⟩
      · have : j = l := Fin.ext (congrArg (@Fin.val n) h)
        subst l
        rfl
      · have hi : col i j < i := j.isLt
        have hk : col k l < k := l.isLt
        exact False.elim (lt_asymm (h ▸ hi : col i j < col k l) (by rw [h']; exact hk))
    · intro e
      induction e using Sym2.inductionOn with
      | mk i j =>
        intro h
        have hij := (G.mem_edgeSet).mp (mem_edgeFinset.mp h)
        rcases lt_or_gt_of_ne hij.ne with hlt | hgt
        · refine ⟨⟨j, ⟨i.val, hlt⟩⟩, ?_, Sym2.eq_swap⟩
          simpa [rowEdges, col] using hij.symm
        · refine ⟨⟨i, ⟨j.val, hgt⟩⟩, ?_, rfl⟩
          simpa [rowEdges, col] using hij
  · rw [card_sigma]
    exact sum_congr rfl fun i _ => (count_ofFn fun j : Fin i.val => G.Adj i (col i j)).symm

/-- The lowest bit of each of `m` consecutive eleven-bit groups. -/
private def mask : Nat → Nat
  | 0 => 0
  | m+1 => 1 + 2048 * mask m

/-- Add the first `k` columns of all `m` groups in parallel. At `k = 11`,
each base-2048 digit contains the number of ones in that group. -/
private def packed (m w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => packed m w k + ((w >>> k) &&& mask m)

private lemma mask_succ (m w k : Nat) :
    (w >>> k) &&& mask (m+1) = (w.testBit k).toNat +
      2048 * (((w >>> 11) >>> k) &&& mask m) := by
  have hm : mask (m+1) % 2^11 = 1 := by rw [mask]; omega
  have hd : mask (m+1) / 2^11 = mask m := by rw [mask]; omega
  have hl : ((w >>> k) % 2^11) &&& 1 = (w.testBit k).toNat := by
    rw [show 1 = 2^1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by decide), Nat.shiftRight_eq_div_pow,
        Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : w / 2 ^ k % 2 = 1 <;> simp [h]
    omega
  rw [← Nat.mod_add_div ((w >>> k) &&& mask (m+1)) (2^11),
      Nat.and_mod_two_pow, Nat.and_div_two_pow, hm, hd, hl,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add, Nat.add_comm k,
      Nat.shiftRight_add]
  rfl

private lemma packed_succ (m w k : Nat) :
    packed (m+1) w k = (bits k w).count true + 2048 * packed m (w >>> 11) k := by
  induction k with
  | zero => simp [packed, bits]
  | succ k ih =>
    rw [packed, packed, mask_succ, ih]
    simp only [bits, List.range_succ, List.map_append, List.count_append, List.map_singleton]
    cases w.testBit k <;> simp <;> omega

private lemma packed_mod (m w : Nat) :
    packed m w 11 % 2047 = (bits (11*m) w).count true % 2047 := by
  induction m generalizing w with
  | zero =>
    have hz (k : Nat) : packed 0 w k = 0 := by
      induction k <;> simp_all [packed, mask]
    simp [hz, bits]
  | succ m ih =>
    have h : bits (11*(m+1)) w = bits 11 w ++ bits (11*m) (w >>> 11) := by
      rw [show 11*(m+1) = 11 + 11*m by omega]
      simp [bits, List.range_add, List.map_map, Function.comp_def]
    rw [h, List.count_append, packed_succ]
    have := ih (w >>> 11)
    omega

/-- The 156 groups cover 1716 bits. Since 2048 ≡ 1 modulo 2047,
reduction adds the digit counts. The sum is at most 1716, so it fits. -/
private def pop (i w : Nat) := packed 156 (w % 2^i) 11 % 2047

private lemma pop_eq {i : Nat} (hi : i ≤ 1716) (w : Nat) :
    pop i w = (bits i w).count true := by
  have h : bits (11*156) (w % 2^i) = bits i w ++ List.replicate (1716-i) false := by
    rw [show 11*156 = i + (1716-i) by omega, bits, List.range_add, List.map_append]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro j hj
      simp [List.mem_range.mp hj]
    · rw [List.map_map]
      have he : (w % 2^i).testBit ∘ (i + ·) = fun _ => false := by
        funext j
        simp
      rw [he, List.map_const', List.length_range]
  rw [pop, packed_mod, h, List.count_append, List.count_replicate, ite_eq_right (by decide),
      Nat.add_zero, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt List.count_le_length (by simp [bits]; omega)

private def total : Nat → List Nat → Nat
  | _, [] => 0
  | i, w :: ws => pop i w + total (i+1) ws

private lemma total_eq (i : Nat) (ws : List Nat) (h : i + ws.length ≤ 1716) :
    total i ws = (matrix i ws).count true := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons] at h
    rw [total, matrix, List.count_append, pop_eq (by omega), ih _ (by omega)]

private theorem verify_edges {n e : Nat} {rows : List Nat}
    (hl : rows.length = n) (hn : n ≤ 1716) (he : total 0 rows = e) :
    (rowGraph n rows).edgeFinset.card = e := by
  rw [edgeFinset_card_triangle, triangle_rowGraph hl, ← total_eq _ _ (by omega), he]

theorem r8_16_edges : (rowGraph 976 rows_r8_16).edgeFinset.card = 191357 :=
  verify_edges (by decide +kernel) (by decide) (by decide +kernel)

theorem r8_17_edges : (rowGraph 1103 rows_r8_17).edgeFinset.card = 243626 :=
  verify_edges (by decide +kernel) (by decide) (by decide +kernel)

theorem r8_18_edges : (rowGraph 1272 rows_r8_18).edgeFinset.card = 313893 :=
  verify_edges (by decide +kernel) (by decide) (by decide +kernel)

theorem r8_20_edges : (rowGraph 1547 rows_r8_20).edgeFinset.card = 452599 :=
  verify_edges (by decide +kernel) (by decide) (by decide +kernel)

theorem r8_21_edges : (rowGraph 1716 rows_r8_21).edgeFinset.card = 545650 :=
  verify_edges (by decide +kernel) (by decide) (by decide +kernel)

end CappedKernelFive
