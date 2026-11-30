-- Prove2me | Theorems.hex_e8.hex_b2.Thm_BN_Vvec_dotProduct_single
-- name    : BN.Vvec_dotProduct_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:09.80113+00:00
-- url     : https://prove2.me/theorems/e8b21cff-a38f-4f00-a008-eb20710f15bb
-- title:
--   BN: Vvec dot Product single
-- statement:
--   The BN construction uses the Vvec dot Product single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L41-L42
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L41-L42

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.Vvec_dotProduct_single : Vvec t q ⬝ᵥ Pi.single 0 1 = a0 t q := by sorry
