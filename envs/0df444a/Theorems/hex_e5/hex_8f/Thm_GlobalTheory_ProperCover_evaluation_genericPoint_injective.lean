-- Prove2me | Theorems.hex_e5.hex_8f.Thm_GlobalTheory_ProperCover_evaluation_genericPoint_injective
-- name    : GlobalTheory.ProperCover.evaluation_genericPoint_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:42:31.863341+00:00
-- url     : https://prove2.me/theorems/e58f6dcf-fa3b-537b-8913-e7d6d618492d
-- title:
--   Proper Cover: evaluation generic Point injective
-- statement:
--   The Proper Cover construction uses the evaluation generic Point injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KrullDimOneOfFiniteGeneric.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KrullDimOneOfFiniteGeneric.lean#L30-L36

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArithmeticVarietyDimZeroFinite
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimOneOfFiniteGeneric
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ProperCover

theorem GlobalTheory.ProperCover.evaluation_genericPoint_injective (X : Scheme.{0}) [IsIntegral X] (V : X.Opens)
    (hV : genericPoint X ∈ V) : Function.Injective (X.evaluation V (genericPoint X) hV) := by sorry
