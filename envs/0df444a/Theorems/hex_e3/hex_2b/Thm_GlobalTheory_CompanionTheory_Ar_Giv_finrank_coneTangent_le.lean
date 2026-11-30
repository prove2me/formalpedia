-- Prove2me | Theorems.hex_e3.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_finrank_coneTangent_le
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.finrank_coneTangent_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:46:54.039461+00:00
-- url     : https://prove2.me/theorems/e32b5964-c4ac-5906-9c9a-8861d533ab98
-- title:
--   Giv: finrank cone Tangent le
-- statement:
--   The Giv construction uses the finrank cone Tangent le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviChartRegularityStatementHolds.lean#L107-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviChartRegularityStatementHolds.lean#L107-L212

import Mathlib
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_ce.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjHoloLocal
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
import Definitions.hex_85.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicInverse
import Definitions.hex_02.hex_30.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChart
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.NineStatements Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)

theorem GlobalTheory.CompanionTheory.Ar.Giv.finrank_coneTangent_le (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [inst : Algebra ℚ Ω] (y : (Σ k, ι k) → Ω) (n : ℕ) (hP : IsArithVar (mCoordIdeal y) (n + 1))
    (hsm : SmoothGenericFibreM y) (z : (Σ k, ι k) → ℂ) (hz : z ∈ mcPts (mCoordIdeal y))
    (T : Submodule ℂ ((Σ k, ι k) → ℂ))
    (hT : ∀ v ∈ T, IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal y) z v) :
    Module.finrank ℂ T ≤ n + Fintype.card K := by sorry
