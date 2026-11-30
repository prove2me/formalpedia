-- Prove2me | Theorems.hex_e0.hex_9a.Thm_BN_tendsto_MX_extend_submatrix
-- name    : BN.tendsto_MX_extend_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:32.277635+00:00
-- url     : https://prove2.me/theorems/e09a9548-336d-562b-8b43-68b85728e8df
-- title:
--   BN: tendsto MX extend submatrix
-- statement:
--   As `ε ↓ 0`, the principal submatrix of `M(X_ε)` converges to `M(X)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L382-L420
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L382-L420

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.tendsto_MX_extend_submatrix (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (xstar : ℝ) :
    Tendsto (fun ε : ℝ =>
        (M (Xconfig s t (configExtendρ ρ ε)
            (configExtendx x xstar))).submatrix
          configIdxEmbed configIdxEmbed)
      (𝓝[>] 0) (𝓝 (M (Xconfig s t ρ x))) := by sorry
