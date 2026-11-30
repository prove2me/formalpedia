-- Prove2me | Theorems.hex_e0.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_coef_differentiableAt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.AnHol.coef_differentiableAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:52.578769+00:00
-- url     : https://prove2.me/theorems/e0dda0bb-fc10-5318-af85-4cb60d9ac04b
-- title:
--   An Hol: coef differentiable At
-- statement:
--   The An Hol construction uses the coef differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformisedEigenFramesTwo.lean#L45-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformisedEigenFramesTwo.lean#L45-L78

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOneStatement
import Definitions.hex_0e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrame
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibilityStatement
import Definitions.hex_79.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FcHoloDetDifferentiableAt
import Definitions.hex_9f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnExponentialFrameMatrix
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_c6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFramesTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.AnHol
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.AnHol.coef_differentiableAt {r g : ℕ} {κ : Type*}
    (X : (Fin m → ℂ) → Fin r → Fin g → ℂ) (Y : (Fin m → ℂ) → κ → Fin g → ℂ)
    (A : (Fin m → ℂ) → Matrix (Fin r) κ ℂ) (b₀ : Fin m → ℂ)
    (hX : ∀ i, DifferentiableAt ℂ (fun b => X b i) b₀) (hY : ∀ n, DifferentiableAt ℂ (fun b => Y b n) b₀)
    (hli : LinearIndependent ℂ (X b₀))
    (hA : ∀ᶠ b in 𝓝 b₀, ∀ n, Y b n = ∑ i, A b i n • X b i) (i : Fin r) (n : κ) :
    DifferentiableAt ℂ (fun b => A b i n) b₀ := by sorry
