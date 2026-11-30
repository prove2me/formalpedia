-- Prove2me | Theorems.hex_f5.hex_0e.Thm_PI_TOW_stepSpan
-- name    : PI.TOW.stepSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:29:17.355548+00:00
-- url     : https://prove2.me/theorems/f50e7ec9-ffce-4c4f-b458-62a7f6153ac0
-- title:
--   TOW: step Span
-- statement:
--   The TOW construction uses the step Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorOperator/OkSmulRight.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorOperator/OkSmulRight.lean#L58-L77

import Mathlib
import Definitions.hex_51.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_FockLin
import Definitions.hex_f0.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_OkSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open PI PI.TOW
open PI.TO
variable {K : Type} [Field K] {n' m : ℕ} {vec : Fin n' → Bool} {TT : Finset (Fin n')} {d : Fin n' → ℕ} {c : ℕ}

theorem PI.TOW.stepSpan : StepSpan := by sorry
