-- Prove2me | Theorems.hex_e2.hex_0a.Thm_GlobalTheory_CompanionTheory_CenTheta_norm_omR
-- name    : GlobalTheory.CompanionTheory.CenTheta.norm_omR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:42:33.330042+00:00
-- url     : https://prove2.me/theorems/e20a115e-4dea-5212-aa0d-2edcc215567f
-- title:
--   Cen Theta: norm om R
-- statement:
--   The Cen Theta construction uses the norm om R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealCentralCharacterEqOne.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealCentralCharacterEqOne.lean#L15-L38

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealCentralCharacterEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta

theorem GlobalTheory.CompanionTheory.CenTheta.norm_omR (n : ℤ) (t : ℝ) (a : ℝˣ) : ‖omR n t a‖ = 1 := by sorry
