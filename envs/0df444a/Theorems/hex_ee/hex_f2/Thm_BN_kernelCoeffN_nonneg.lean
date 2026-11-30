-- Prove2me | Theorems.hex_ee.hex_f2.Thm_BN_kernelCoeffN_nonneg
-- name    : BN.kernelCoeffN_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:44.186708+00:00
-- url     : https://prove2.me/theorems/eef22347-c608-4343-bab8-4140175690ba
-- title:
--   BN: kernel Coeff N nonneg
-- statement:
--   The BN construction uses the kernel Coeff N nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L60-L61
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L60-L61

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.kernelCoeffN_nonneg (hq : ∀ i, 0 < q i) : 0 ≤ kernelCoeffN t q := by sorry
