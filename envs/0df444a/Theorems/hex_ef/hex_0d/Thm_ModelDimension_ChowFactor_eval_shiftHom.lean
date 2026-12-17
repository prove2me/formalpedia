-- Prove2me | Theorems.hex_ef.hex_0d.Thm_ModelDimension_ChowFactor_eval_shiftHom
-- name    : ModelDimension.ChowFactor.eval_shiftHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:52:27.154812+00:00
-- url     : https://prove2.me/theorems/ef0d9876-9cec-5da1-aca1-a635191212f9
-- title:
--   Chow Factor: eval shift Hom
-- statement:
--   The Chow Factor construction uses the eval shift Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L50-L58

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

theorem ModelDimension.ChowFactor.eval_shiftHom (x c u : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    eval u (shiftHom x c p) = eval (fun j => u j - c j * ∑ i, u i * x i) p := by sorry
