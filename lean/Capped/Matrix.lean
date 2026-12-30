import Capped.MatrixData
import Capped.MatrixRows

/-! Kernel-checked identities between the recipe rows and the frozen
lower-triangular row lists. -/

namespace CappedKernelMatrix
open CappedSemantic CappedRecipes CappedMatrixData

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

theorem r8_16_eq : semanticRows r8_16 = rows_r8_16 :=
  checkRows_sound (by decide +kernel)

theorem r8_17_eq : semanticRows r8_17 = rows_r8_17 :=
  checkRows_sound (by decide +kernel)

theorem r8_18_eq : semanticRows r8_18 = rows_r8_18 :=
  checkRows_sound (by decide +kernel)

theorem r8_20_eq : semanticRows r8_20 = rows_r8_20 :=
  checkRows_sound (by decide +kernel)

theorem r8_21_eq : semanticRows r8_21 = rows_r8_21 :=
  checkRows_sound (by decide +kernel)

end CappedKernelMatrix
