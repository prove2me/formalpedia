-- Prove2me | Theorems.hex_e1.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Rate_abs_mInt_le_of_lintegral
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Rate.abs_mInt_le_of_lintegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:25:44.250845+00:00
-- url     : https://prove2.me/theorems/e101daa4-1047-523e-8f48-2743ecc69b18
-- title:
--   Rate: abs m Int le of lintegral
-- statement:
--   The Rate construction uses the abs m Int le of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereRegularizationLogLogBound.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereRegularizationLogLogBound.lean#L129-L137

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_b9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Rate
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.PB.Rate.abs_mInt_le_of_lintegral [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (A : FinHolAtlas e X) (F : Fin e → LocPot X) (hp : ∀ i, IsPotential A (F i)) (hpsh : ∀ i, IsPsh A (F i))
    (g : X → ℝ) (hg : Continuous g) (B : ℝ) (hB : 0 ≤ B)
    (h : ∫⁻ y, ENNReal.ofReal |g y| ∂maMeasure A F ≤ ENNReal.ofReal B) : |mInt A F g| ≤ B := by sorry
