-- Prove2me | Theorems.hex_fd.hex_66.Thm_ModelDimension_ChowFactor_prod_linForm_dvd
-- name    : ModelDimension.ChowFactor.prod_linForm_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:59.829708+00:00
-- url     : https://prove2.me/theorems/fd663ff8-41ba-5939-b950-360fe8bdcf37
-- title:
--   Chow Factor: prod lin Form dvd
-- statement:
--   The Chow Factor construction uses the prod lin Form dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L123-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L123-L145

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.ChowFactor
noncomputable section
variable {n : ℕ}

theorem ModelDimension.ChowFactor.prod_linForm_dvd (P : Finset (Fin n → ℂ)) (h0 : ∀ x ∈ P, x ≠ 0)
    (hprop : ∀ x ∈ P, ∀ x' ∈ P, ∀ t : ℂ, x' = t • x → x' = x)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : ∀ x ∈ P, linForm x ∣ Q) :
    ∏ x ∈ P, linForm x ∣ Q := by sorry
