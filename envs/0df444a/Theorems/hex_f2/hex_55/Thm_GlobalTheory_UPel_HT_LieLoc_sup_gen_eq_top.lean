-- Prove2me | Theorems.hex_f2.hex_55.Thm_GlobalTheory_UPel_HT_LieLoc_sup_gen_eq_top
-- name    : GlobalTheory.UPel.HT.LieLoc.sup_gen_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:40.343057+00:00
-- url     : https://prove2.me/theorems/f2554fd5-ba49-533a-a136-00c9a2461500
-- title:
--   Lie Loc: sup gen eq top
-- statement:
--   The Lie Loc construction uses the sup gen eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionOfBasicOpenCover.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionOfBasicOpenCover.lean#L48-L58

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberMorphismEqOfLocal
import Definitions.hex_f1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionOfBasicOpenCover
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLoc
open scoped TensorProduct
variable {R' O M : Type} [CommRing R'] [CommRing O] [AddCommGroup M] [Module R' M]
  (μ : O →+* Module.End R' M)

theorem GlobalTheory.UPel.HT.LieLoc.sup_gen_eq_top (τ₁ τ₂ : O →+* R') (h : Ideal.span (Set.range fun x => τ₁ x - τ₂ x) = ⊤) :
    Ideal.span (Set.range (gen τ₁)) ⊔ Ideal.span (Set.range (gen τ₂)) = ⊤ := by sorry
