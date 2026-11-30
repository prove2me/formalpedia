-- Prove2me | Theorems.hex_f1.hex_21.Thm_PI_Bochner_ofR_eq_re
-- name    : PI.Bochner.ofR_eq_re
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:23.145141+00:00
-- url     : https://prove2.me/theorems/f121347b-c755-52dd-a9d1-3991e24af4a9
-- title:
--   Bochner: of R eq re
-- statement:
--   The Bochner construction uses the of R eq re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L57-L58

import Mathlib
import Definitions.hex_f1.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
import Definitions.hex_1f.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_RMKComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate ComplexOrder CompactlySupported
open PI PI.Bochner
variable {X : Type*} [TopologicalSpace X]
variable (Λ : C(X, ℂ) →ₗ[ℂ] ℂ) (hΛ : ∀ f : C(X, ℂ), 0 ≤ Λ (star f * f))
include hΛ

theorem PI.Bochner.ofR_eq_re (g : C(X, ℝ)) : Λ (ofR g) = ((Λ (ofR g)).re : ℂ) := by sorry
