-- Prove2me | Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
-- name    : P2M_BN_configExtend__last_25fc774a4db8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:06:23.585138+00:00
-- url     : https://prove2.me/theorems/e6b47e46-8b47-5552-b72a-ba6514e4830b
-- title:
--   P2 M BN config Extend  last 25fc774a4db8: P2 M BN config Extend  last 25fc774a4db8
-- statement:
--   The P2 M BN config Extend  last 25fc774a4db8 construction uses the P2 M BN config Extend  last 25fc774a4db8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L103-L105
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L103-L105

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

theorem P2M_BN_configExtend__last_25fc774a4db8 (ρ : Fin p → ℝ) (ε : ℝ) :
    configExtendρ ρ ε (Fin.last p) = ε := by sorry

alias «BN».«configExtendρ_last» := P2M_BN_configExtend__last_25fc774a4db8
