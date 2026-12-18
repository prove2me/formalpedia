-- Prove2me | Theorems.hex_e4.hex_ea.Thm_GlobalTheory_BcUnique_dens_loc_prod
-- name    : GlobalTheory.BcUnique.dens_loc_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:52:10.538502+00:00
-- url     : https://prove2.me/theorems/e4ea1727-9b6c-5600-a784-c4a1c1fc44ed
-- title:
--   Bc Unique: dens loc prod
-- statement:
--   The Bc Unique construction uses the dens loc prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralConstantFamily.lean#L96-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralConstantFamily.lean#L96-L117

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByParts
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChart
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_a1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
import Definitions.hex_f8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePullbackFormLocalCoordinatesStatement
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProductStatement
import Definitions.hex_a4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphereStatement
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupportStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPullbackFunctionFamilyAtlasStatement
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLineStatement
import Definitions.hex_e9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFibreIntegralCutoffStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralConstantFamily
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique
variable {M : Type} [TopologicalSpace M] (A : HolAtlas M 1)

theorem GlobalTheory.BcUnique.dens_loc_prod {γ : (famAtlas A).Fld} (hγ : (famAtlas A).IsForm γ) (χ : M → ℝ) (j : A.ι) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v : V 1) (w : ℂ) :
    (dens ((famAtlas A).loc ((famAtlas A).fn (fun y => χ y.1) *
      ((famAtlas A).ddc ((famAtlas A).fn fun y => y.2.elim 0 φ) * γ)) (j, sphFin)
        (appendV 1 1 (v, EuclideanSpace.single 0 w)))).re =
      (dens (A.loc (A.fn χ * (famAtlas A).pullback A (fib (w : OnePoint ℂ)) γ) j v)).re *
        (Laplacian.laplacian φ w / (4 * π)) := by sorry
