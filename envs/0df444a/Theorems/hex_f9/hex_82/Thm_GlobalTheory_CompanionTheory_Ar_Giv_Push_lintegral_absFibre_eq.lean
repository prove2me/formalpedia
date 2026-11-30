-- Prove2me | Theorems.hex_f9.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_lintegral_absFibre_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Push.lintegral_absFibre_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:15.724597+00:00
-- url     : https://prove2.me/theorems/f982d213-03f9-50dd-aa03-a4b435365ea0
-- title:
--   Push: lintegral abs Fibre eq
-- statement:
--   The Push construction uses the lintegral abs Fibre eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FiniteFibresOfAnalyticLocalDiffeo.lean#L19-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FiniteFibresOfAnalyticLocalDiffeo.lean#L19-L129

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_43.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteFibresOfAnalyticLocalDiffeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open LintegralFibSum

theorem GlobalTheory.CompanionTheory.Ar.Giv.Push.lintegral_absFibre_eq {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (q : X → Fin e → ℂ) (S : Set X) (G : X → ℝ)
    (hS : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) = 0)
    (hq : ∀ x ∉ S, ∀ j, x ∈ (A.chart j).source →
      AnalyticAt ℂ (q ∘ (A.chart j).symm) (A.chart j x) ∧
        LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) (A.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hfin : ∀ y, (q ⁻¹' {y} \ S).Finite)
    (hsm : ∀ x ∉ S, ∀ i k, x ∈ (A.chart k).source →
      ContDiffAt ℝ 2 ((Φ i).φ x ∘ (A.chart k).symm) (A.chart k x))
    (hGm : ∀ j, AEStronglyMeasurable (fun u => G ((A.chart j).symm u) * locDens A Φ j u)
      (volume.restrict (A.chart j).target))
    (Pt : ChartPartition A) :
    ∫⁻ y, ENNReal.ofReal (∑ᶠ x ∈ q ⁻¹' {y} \ S, |G x * pushDens A Φ q x|) =
      ∑ j, ∫⁻ u in (A.chart j).target, ENNReal.ofReal
        |Pt.χ j ((A.chart j).symm u) * G ((A.chart j).symm u) * locDens A Φ j u| := by sorry
