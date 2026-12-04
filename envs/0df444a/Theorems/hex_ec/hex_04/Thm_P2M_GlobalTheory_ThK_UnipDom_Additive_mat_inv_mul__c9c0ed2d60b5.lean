-- Prove2me | Theorems.hex_ec.hex_04.Thm_P2M_GlobalTheory_ThK_UnipDom_Additive_mat_inv_mul__c9c0ed2d60b5
-- name    : P2M_GlobalTheory_ThK_UnipDom_Additive_mat_inv_mul__c9c0ed2d60b5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:31.258048+00:00
-- url     : https://prove2.me/theorems/ec0442c7-c402-5f7e-82ca-09e02c42836c
-- title:
--   P2 M Global Theory Th K Unip Dom Additive mat inv mul  c9c0ed2d60b5: P2 M Global Theory Th K Unip Dom Additive mat inv mul  c9c0ed2d60b5
-- statement:
--   The P2 M Global Theory Th K Unip Dom Additive mat inv mul  c9c0ed2d60b5 construction uses the P2 M Global Theory Th K Unip Dom Additive mat inv mul  c9c0ed2d60b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L47-L49

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ThK_UnipDom_Additive_mat_inv_mul__c9c0ed2d60b5 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (u : UA σ J) : mat u⁻¹ * mat u = 1 := by sorry

alias «GlobalTheory».«ThK».«UnipDom».«Additive».«mat_inv_mul'» := P2M_GlobalTheory_ThK_UnipDom_Additive_mat_inv_mul__c9c0ed2d60b5
