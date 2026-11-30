-- Prove2me | Theorems.hex_df.hex_35.Thm_BN_configH_extend_pos
-- name    : BN.configH_extend_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:32:10.122505+00:00
-- url     : https://prove2.me/theorems/df350a03-2e51-5596-80b0-a6a039078c0c
-- title:
--   BN: config H extend pos
-- statement:
--   Each new `H i` is strictly positive: `(x* - t i)_+ > 0` and `ε > 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L227-L238
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L227-L238

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.configH_extend_pos (t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε) {xstar : ℝ}
    (hxstar : ∀ i, t i < xstar) (i : Fin k) :
    0 < configH t (configExtendρ ρ ε) (configExtendx x xstar) i := by sorry
