-- Prove2me | Theorems.hex_f8.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartDivisorComponents_mem_segreChartSet_of_forall_d4828d5fdd3a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ChartDivisorComponents_mem_segreChartSet_of_forall_d4828d5fdd3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:10.328355+00:00
-- url     : https://prove2.me/theorems/f8ebca1f-d1c1-5a4f-afee-41c3f3233b62
-- title:
--   P2 M Ground Theory Heights  Heights Targets Chart Divisor Components mem segre Chart Set of forall d4828d5fdd3a: P2 M Ground Theory Heights  Heights Targets Chart Divisor Components mem segre Chart Se
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Chart Divisor Components mem segre Chart Set of forall d4828d5fdd3a construction uses the P2 M Ground Theory Heights  Heights Targets Chart Divisor Components mem segre Chart Set of forall d4828d5fdd3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartDivisorComponents.lean#L45-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartDivisorComponents.lean#L45-L76

import Mathlib
import Definitions.hex_5d.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisorComponents
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_ce.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionComponents
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ba.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDivisorComponents
import Theorems.hex_e3.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_chartLift_blockNonzero_4a49d0f77c5b
import Theorems.hex_5a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_chartLift_segre_apply_6eeb1c8817f9
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_19.hex_83.Thm_P2M_GroundTheory_Heights__Heights_segre_chartLift_cde5bc6f2110
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsArithVar IsSectionOn divSupp IsHorizontal IsRelevant IsMultiHomogIdeal mcPts
  segre divSupp_finite divSuppArith mcPts_smul)
open GroundTheory.Heights₂.Heights (segreChartSet segreChartIdeal segreChartComponents mem_segreChartComponents chartLift
  chartLift_segre_apply segre_chartLift chartLift_blockNonzero)
open GroundTheory.Heights₂.Heights.Targets.ChartDivisorComponents
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Targets_ChartDivisorComponents_mem_segreChartSet_of_forall_d4828d5fdd3a {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) (σ : Fin m ≃ ((k : K) → ι k))
    (i : (k : K) → ι k) {x : Fin m → ℂ} (hx : ∀ f ∈ segreChartIdeal P σ i, eval x f = 0) :
    x ∈ segreChartSet P σ i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ChartDivisorComponents».«mem_segreChartSet_of_forall» := P2M_GroundTheory_Heights__Heights_Targets_ChartDivisorComponents_mem_segreChartSet_of_forall_d4828d5fdd3a
