-- Prove2me | Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_isRegularLocalRing_chart
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.isRegularLocalRing_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:05:28.376606+00:00
-- url     : https://prove2.me/theorems/fef5919c-8acf-584c-899d-022e25f27838
-- title:
--   Smooth Man: is Regular Local Ring chart
-- statement:
--   The Smooth Man construction uses the is Regular Local Ring chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsAnalyticLogResolution.lean#L205-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsAnalyticLogResolution.lean#L205-L239

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_79.hex_e8.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartB
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Definitions.hex_d4.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionTransitionPolynomial
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_6f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionLocalChartPolynomial
import Definitions.hex_db.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRing
import Definitions.hex_4f.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStandardSmoothLocalization
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Theorems.hex_b9.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Reg_isRegularLocalRing_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct KaehlerDifferential

theorem GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.isRegularLocalRing_chart (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (e : ℕ) (hP : IsArithVar (mCoordIdeal y) (e + 1))
    (hsm : SmoothGenericFibreM y) (p : (k : K) → ι k) (x)
    (hx : x ∈ GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.src (pC (mCoordIdeal y)) p) :
    IsRegularLocalRing (ReciprocityTheory.AnForm.R.locRing (GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.ideal (pC (mCoordIdeal y)) p)
      (GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.coord (pC (mCoordIdeal y)) p x)) ∧
    ringKrullDim (ReciprocityTheory.AnForm.R.locRing (GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.ideal (pC (mCoordIdeal y)) p)
      (GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.coord (pC (mCoordIdeal y)) p x)) = e := by sorry
