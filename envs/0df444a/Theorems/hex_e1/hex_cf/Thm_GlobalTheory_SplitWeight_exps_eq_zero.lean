-- Prove2me | Theorems.hex_e1.hex_cf.Thm_GlobalTheory_SplitWeight_exps_eq_zero
-- name    : GlobalTheory.SplitWeight.exps_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:04:27.602969+00:00
-- url     : https://prove2.me/theorems/e1cf522e-6156-5b23-adff-85a5295db649
-- title:
--   Split Weight: exps eq zero
-- statement:
--   The Split Weight construction uses the exps eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsWeightEqAbsInfType.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsWeightEqAbsInfType.lean#L21-L45

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeightEqAbsInfType
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.SplitWeight

theorem GlobalTheory.SplitWeight.exps_eq_zero {L I : Type} [Field L] [NumberField L] [Fintype I] (φ : I → L →+* ℂ)
    (h1 : Function.Injective φ) (h2 : ∀ i j, φ i ≠ (starRingEnd ℂ).comp (φ j)) (c : I → ℤ)
    (h : ∀ k : L, k ≠ 0 → ∏ i, (φ i k / ((‖φ i k‖ : ℝ) : ℂ)) ^ c i = 1) : c = 0 := by sorry
