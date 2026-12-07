-- Prove2me | Theorems.hex_e6.hex_43.Thm_GlobalTheory_CompanionTheory_IwasawaBound_real_bound
-- name    : GlobalTheory.CompanionTheory.IwasawaBound.real_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:10.465805+00:00
-- url     : https://prove2.me/theorems/e6435a9c-702a-5ff2-a02f-2952cac89e9e
-- title:
--   Iwasawa Bound: real bound
-- statement:
--   The Iwasawa Bound construction uses the real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L82-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L82-L115

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaBound
open Matrix GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm

theorem GlobalTheory.CompanionTheory.IwasawaBound.real_bound {B t m A : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hm1 : B⁻¹ ≤ m) (hm2 : m ≤ B)
    (hA : t = A * m ^ 2) :
    (B ^ 2 * max 1 (max t t⁻¹))⁻¹ ≤ A ∧ A ≤ B ^ 2 * max 1 (max t t⁻¹) ∧
      (B ^ 2 * max 1 (max t t⁻¹))⁻¹ ≤ m ∧ m ≤ B ^ 2 * max 1 (max t t⁻¹) ∧
      1 ≤ B ^ 2 * max 1 (max t t⁻¹) := by sorry
