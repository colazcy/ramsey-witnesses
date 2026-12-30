import Capped.Five

/-!
# Exact graph parameters

The positive witnesses are small enough to check pair by pair. Along with
the exclusions in Five.lean they determine both clique and independence
numbers. In each quotient the chosen centres attain the independent-set bound.
-/
namespace CappedKernelFive
open SimpleGraph Witness CappedMatrixData

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

local instance {n : Nat} {rows : List Nat} : DecidableRel (rowGraph n rows).Adj := by
  intro x y
  unfold rowGraph
  infer_instance

private theorem clique_eq {n k : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (h : G.CliqueFree (k + 1)) (w : G.IsNClique k s) : G.cliqueNum = k := by
  apply le_antisymm
  · obtain ⟨u, hu⟩ := G.exists_isNClique_cliqueNum
    have hb := CappedQuotientProjection.clique_card_lt_of_cliqueFree h hu.isClique
    rw [hu.card_eq] at hb
    exact Nat.le_of_lt_succ hb
  · exact w.card_eq ▸ w.isClique.card_le_cliqueNum

theorem r8_16_clique : (rowGraph 976 rows_r8_16).IsNClique 7
    {0, 75, 87, 91, 234, 250, 409} := by decide +kernel

theorem r8_16_independent : (rowGraph 976 rows_r8_16)ᶜ.IsNClique 15
    {12, 54, 138, 222, 327, 348, 369, 579, 588, 594,
     597, 600, 736, 739, 745} := by decide +kernel

theorem r8_16_exact :
    (rowGraph 976 rows_r8_16).cliqueNum = 7 ∧ (rowGraph 976 rows_r8_16).indepNum = 15 := by
  rw [← cliqueNum_compl]
  exact ⟨clique_eq r8_16_witness.1 r8_16_clique,
    clique_eq r8_16_witness.2 r8_16_independent⟩

theorem q16_exact : (rowGraph 56 CappedQData16.qRows).indepNum = 10 := by
  rw [← cliqueNum_compl]
  exact clique_eq CappedKernelQ16.checked (s := {0, 1, 2, 4, 10, 14, 15, 17, 27, 29})
    (by decide +kernel)

theorem r8_17_clique : (rowGraph 1103 rows_r8_17).IsNClique 7
    {0, 33, 45, 61, 87, 91, 388} := by decide +kernel

theorem r8_17_independent : (rowGraph 1103 rows_r8_17)ᶜ.IsNClique 16
    {12, 159, 222, 306, 411, 432, 537, 558, 600, 609,
     615, 618, 621, 694, 697, 703} := by decide +kernel

theorem r8_17_exact :
    (rowGraph 1103 rows_r8_17).cliqueNum = 7 ∧ (rowGraph 1103 rows_r8_17).indepNum = 16 := by
  rw [← cliqueNum_compl]
  exact ⟨clique_eq r8_17_witness.1 r8_17_clique,
    clique_eq r8_17_witness.2 r8_17_independent⟩

theorem q17_exact : (rowGraph 63 CappedQData17.qRows_r8_17).indepNum = 11 := by
  rw [← cliqueNum_compl]
  exact clique_eq CappedKernelQ17.checked (s := {0, 1, 3, 6, 7, 10, 19, 25, 26, 34, 43})
    (by decide +kernel)

theorem r8_18_clique : (rowGraph 1272 rows_r8_18).IsNClique 7
    {0, 1, 2, 45, 61, 598, 1260} := by decide +kernel

theorem r8_18_independent : (rowGraph 1272 rows_r8_18)ᶜ.IsNClique 17
    {117, 222, 306, 432, 537, 558, 600, 621, 684, 831,
     966, 972, 975, 978, 988, 991, 997} := by decide +kernel

theorem r8_18_exact :
    (rowGraph 1272 rows_r8_18).cliqueNum = 7 ∧ (rowGraph 1272 rows_r8_18).indepNum = 17 := by
  rw [← cliqueNum_compl]
  exact ⟨clique_eq r8_18_witness.1 r8_18_clique,
    clique_eq r8_18_witness.2 r8_18_independent⟩

theorem q18_exact : (rowGraph 72 CappedQData18.qRows_r8_18).indepNum = 12 := by
  rw [← cliqueNum_compl]
  exact clique_eq CappedKernelQ18.checked (s := {0, 1, 3, 6, 7, 12, 22, 24, 27, 39, 42, 56})
    (by decide +kernel)

theorem r8_20_clique : (rowGraph 1547 rows_r8_20).IsNClique 7
    {0, 77, 87, 91, 133, 143, 199} := by decide +kernel

theorem r8_20_independent : (rowGraph 1547 rows_r8_20)ᶜ.IsNClique 19
    {75, 138, 180, 348, 495, 537, 558, 600, 726, 768,
     957, 1062, 1071, 1077, 1080, 1083, 1282, 1285, 1291} := by decide +kernel

theorem r8_20_exact :
    (rowGraph 1547 rows_r8_20).cliqueNum = 7 ∧ (rowGraph 1547 rows_r8_20).indepNum = 19 := by
  rw [← cliqueNum_compl]
  exact ⟨clique_eq r8_20_witness.1 r8_20_clique,
    clique_eq r8_20_witness.2 r8_20_independent⟩

theorem q20_exact : (rowGraph 87 CappedQData20.qRows_r8_20).indepNum = 14 := by
  rw [← cliqueNum_compl]
  exact clique_eq CappedKernelQ20.checked (s := {0, 1, 2, 8, 10, 11, 15, 23, 24, 28, 29, 36, 63, 65})
    (by decide +kernel)

theorem r8_21_clique : (rowGraph 1716 rows_r8_21).IsNClique 7
    {0, 33, 45, 61, 150, 154, 178} := by decide +kernel

theorem r8_21_independent : (rowGraph 1716 rows_r8_21)ᶜ.IsNClique 20
    {75, 159, 180, 327, 390, 537, 579, 600, 684, 705,
     726, 852, 957, 1050, 1056, 1059, 1062, 1345, 1348, 1354} := by decide +kernel

theorem r8_21_exact :
    (rowGraph 1716 rows_r8_21).cliqueNum = 7 ∧ (rowGraph 1716 rows_r8_21).indepNum = 20 := by
  rw [← cliqueNum_compl]
  exact ⟨clique_eq r8_21_witness.1 r8_21_clique,
    clique_eq r8_21_witness.2 r8_21_independent⟩

theorem q21_exact : (rowGraph 96 CappedQData21.qRows_r8_21).indepNum = 15 := by
  rw [← cliqueNum_compl]
  exact clique_eq CappedKernelQ21.checked (s := {0, 1, 4, 6, 10, 11, 15, 24, 30, 33, 51, 56, 59, 62, 68})
    (by decide +kernel)

end CappedKernelFive
