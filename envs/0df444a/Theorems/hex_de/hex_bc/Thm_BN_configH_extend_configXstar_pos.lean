-- Prove2me | Theorems.hex_de.hex_bc.Thm_BN_configH_extend_configXstar_pos
-- name    : BN.configH_extend_configXstar_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:11.016362+00:00
-- url     : https://prove2.me/theorems/debcb771-ae4c-5a99-8493-6f29382d892c
-- title:
--   BN: config H extend config Xstar pos
-- statement:
--   The BN construction uses the config H extend config Xstar pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L252-L255
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L252-L255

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

theorem BN.configH_extend_configXstar_pos (t : Fin k → ℝ) {ρ : Fin p → ℝ}
    (hρ : ∀ j, 0 < ρ j) (x : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin k) :
    0 < configH t (configExtendρ ρ ε) (configExtendx x (configXstar t)) i := by sorry
