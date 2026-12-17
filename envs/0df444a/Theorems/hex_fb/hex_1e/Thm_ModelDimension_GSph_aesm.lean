-- Prove2me | Theorems.hex_fb.hex_1e.Thm_ModelDimension_GSph_aesm
-- name    : ModelDimension.GSph.aesm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:39:23.44122+00:00
-- url     : https://prove2.me/theorems/fb1e9df6-f12b-54c1-b136-7bea944be8dc
-- title:
--   GSph: aesm
-- statement:
--   The GSph construction uses the aesm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L125-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L125-L167

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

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
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}

theorem ModelDimension.GSph.aesm (h : HermNorm n) (G : (Fin e × Fin n → ℂ) → ℝ)
    (hG : AEStronglyMeasurable (fun u => G (nrmGroups h e u)) (volume.restrict (ballProd h e))) :
    AEStronglyMeasurable (fun u => G (nrmGroups h e u)) volume := by sorry
