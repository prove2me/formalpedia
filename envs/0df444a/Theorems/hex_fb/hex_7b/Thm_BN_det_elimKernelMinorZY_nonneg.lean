-- Prove2me | Theorems.hex_fb.hex_7b.Thm_BN_det_elimKernelMinorZY_nonneg
-- name    : BN.det_elimKernelMinorZY_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:48:28.983407+00:00
-- url     : https://prove2.me/theorems/fb7b619d-0a94-5dbd-8c42-8580b9a5d09d
-- title:
--   BN: det elim Kernel Minor ZY nonneg
-- statement:
--   EL10: a last truncated-square row still gives a nonnegative minor.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L974-L994
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L974-L994

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.det_elimKernelMinorZY_nonneg (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (xval : ℝ) (hx : 0 ≤ xval) {m : ℕ} {e : Fin m → Fin k}
    (he : Monotone e) {jidx : Fin k} (hj : ∀ i, e i ≤ jidx) :
    0 ≤ (elimKernelMinorZY t xval e jidx).det := by sorry
