-- Prove2me | Theorems.hex_fe.hex_a3.Thm_GlobalTheory_T_exp_and_log_power_le_linear
-- name    : GlobalTheory.T.exp_and_log_power_le_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:32:04.294163+00:00
-- url     : https://prove2.me/theorems/fea31b21-4be6-526e-8028-9d157bb2333d
-- title:
--   T: exp and log power le linear
-- statement:
--   The T construction uses the exp and log power le linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpAndLogPowerLeLinearStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpAndLogPowerLeLinearStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exp_and_log_power_le_linear : ∀ d : ℕ, ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → Real.exp (-(s ^ 2)⁻¹ / 3) ≤ C * s ∧ Real.log ((s ^ 2)⁻¹) ^ d / (s ^ 2)⁻¹ ≤ C * s := by sorry
