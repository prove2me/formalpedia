-- Prove2me | Theorems.hex_ea.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_core
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.MuLimit.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:31.000868+00:00
-- url     : https://prove2.me/theorems/eaf25f76-b72c-56d8-a1b6-e54a5c1721b2
-- title:
--   Mu Limit: core
-- statement:
--   The Mu Limit construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MeasureLimitStatementHolds.lean#L373-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MeasureLimitStatementHolds.lean#L373-L477

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHolds
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_40.hex_40.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem GlobalTheory.CompanionTheory.Ar.Giv.MuLimit.core (X : ComponentSetting D O Lt) (B : ℕ) (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ))
    (hQ : IsGoodProj (mCoordIdeal D.y) Q) (g : ((Σ k, ι k) → ℂ) → ℝ) (G₀ : X.M.Xc → ℝ) (Cg : ℝ)
    (hm : @Measurable X.M.Xc ℝ (borel X.M.Xc) _ (X.S.R.Yo.indicator G₀))
    (hb : ∀ x ∈ X.S.R.Yo, |G₀ x| ≤ Cg + Cg * Real.log (X.S.R.r x))
    (hg : ∀ z ∈ mcPts (mCoordIdeal D.y), X.M.proj z ∈ X.S.R.Yo → g z = G₀ (X.M.proj z)) :
    MIntegrable X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) G₀ ∧
    ptsIntegralAt (mCoordIdeal D.y) Q (fun _ z => Real.log ((muLine X.H).h z)) g =
      mInt X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) G₀ ∧
    Tendsto (fun t => ptsIntegralAt (mCoordIdeal D.y) Q (fun _ z => Real.log ((muReg X.H X.S B t).h z)) g)
      (𝓝[>] 0) (𝓝 (mInt X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) G₀)) ∧
    (∀ j, volume ((X.M.atlas.chart j).target ∩ (X.M.atlas.chart j).symm ⁻¹' X.S.R.Yoᶜ) = 0) ∧
    (∀ j, ∀ y ∈ (X.M.atlas.chart j).target, (X.M.atlas.chart j).symm y ∈ X.S.R.Yo →
      0 ≤ locDens X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) j y) := by sorry
