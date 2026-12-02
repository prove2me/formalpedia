-- Prove2me | Theorems.hex_fa.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_Mix_tendstoUniformlyOn_const__50546e2473a5
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Giv_Mix_tendstoUniformlyOn_const__50546e2473a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:05:08.632224+00:00
-- url     : https://prove2.me/theorems/fac38ecc-2f7b-5801-87cf-e2a0cc61f203
-- title:
--   P2 M Global Theory Companion Theory Ar Giv Mix tendsto Uniformly On const  50546e2473a5: P2 M Global Theory Companion Theory Ar Giv Mix tendsto Uniformly On const  50546e2473a5
-- statement:
--   The P2 M Global Theory Companion Theory Ar Giv Mix tendsto Uniformly On const  50546e2473a5 construction uses the P2 M Global Theory Companion Theory Ar Giv Mix tendsto Uniformly On const  50546e2473a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TopMixedLimitOfResolution.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TopMixedLimitOfResolution.lean#L43-L45

import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_91.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChartStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
import Definitions.hex_d2.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberTelescopingStatement
import Definitions.hex_50.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightUniformOnCompactStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshDoublePositivePotentialStatement
import Definitions.hex_36.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricFormulaStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_29.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralLimitOnModelStatement
import Definitions.hex_ae.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Mix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Mix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Giv_Mix_tendstoUniformlyOn_const__50546e2473a5 {α β : Type*} [UniformSpace β] (F : α → β) (s : Set α) :
    TendstoUniformlyOn (fun _ : ℝ => F) F (𝓝[>] 0) s := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Giv».«Mix».«tendstoUniformlyOn_const'» := P2M_GlobalTheory_CompanionTheory_Ar_Giv_Mix_tendstoUniformlyOn_const__50546e2473a5
