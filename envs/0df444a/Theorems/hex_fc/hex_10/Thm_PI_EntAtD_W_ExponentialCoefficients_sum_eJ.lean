-- Prove2me | Theorems.hex_fc.hex_10.Thm_PI_EntAtD_W_ExponentialCoefficients_sum_eJ
-- name    : PI.EntAtD.W.ExponentialCoefficients.sum_eJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:29.750845+00:00
-- url     : https://prove2.me/theorems/fc109679-86ec-55a6-8bf5-013e329fc664
-- title:
--   Exponential Coefficients: sum e J
-- statement:
--   The Exponential Coefficients construction uses the sum e J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/ExpCoeff.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/ExpCoeff.lean#L33-L42

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_0f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_ExpCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.ExponentialCoefficients
variable {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ}

theorem PI.EntAtD.W.ExponentialCoefficients.sum_eJ (k : JI H N0 N1 → ℕ) : ∑ j, k j • eJ j = eK k := by sorry
