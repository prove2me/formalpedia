-- Prove2me | Theorems.hex_eb.hex_1d.Thm_GlobalTheory_CompanionTheory_HasseGp_inf_iff
-- name    : GlobalTheory.CompanionTheory.HasseGp.inf_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:44.687031+00:00
-- url     : https://prove2.me/theorems/eb1dfbd4-f151-514d-b0db-a6822c1cde7d
-- title:
--   Hasse Gp: inf iff
-- statement:
--   The Hasse Gp construction uses the inf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasseNormGroupProperty.lean#L180-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasseNormGroupProperty.lean#L180-L210

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HasseGp
open GlobalTheory.QuadSymbol Matrix
open GroundTheory.Automorphic.Reduction (finEval infEval)
open GroundTheory.Global.AdicLiesOver
open AdeleBaseChange SemiLocal
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.HasseGp.inf_iff (e : Module.Basis (Fin 2) ℚ K) (h0 : e 0 = 1) {δ : ℚ}
    (h1 : e 1 * e 1 = algebraMap ℚ K δ) (hneg : δ < 0) (u : Jd) :
    (∀ v, IdeleGroup.infiniteProj v u ∈ (IdeleNorm.infiniteLocalNorm K v).range) ↔
      0 < RationalIdeles.realEquiv (u : 𝔸[ℚ]).1 := by sorry
