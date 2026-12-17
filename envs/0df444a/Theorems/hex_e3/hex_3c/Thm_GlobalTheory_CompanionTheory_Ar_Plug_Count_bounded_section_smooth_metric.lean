-- Prove2me | Theorems.hex_e3.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Count_bounded_section_smooth_metric
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.Count.bounded_section_smooth_metric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:25.969476+00:00
-- url     : https://prove2.me/theorems/e33cb9f7-fefb-5600-aeda-5ffd21715a17
-- title:
--   Count: bounded section smooth metric
-- statement:
--   The Count construction uses the bounded section smooth metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FullIntersectionHeightBound.lean#L245-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FullIntersectionHeightBound.lean#L245-L298

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_6b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBoundStatement
import Definitions.hex_fe.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithmeticDegreePositiveHermStatement
import Definitions.hex_5b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightThresholdLimitCoefficientsStatement
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_30.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionHeightBound
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Count
open MvPolynomial GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Plug.Count.bounded_section_smooth_metric (y : (Σ k, ι k) → Ω) (A : HermLine ι) (τ : ℕ) (s : Ω) (hA : IsSmoothHerm A)
    (hs : s ∈ chartLatNm y A.a τ) :
    ∃ C : ℝ, 0 < C ∧ IsBoundedH (mCoordIdeal y) y A τ C s := by sorry
