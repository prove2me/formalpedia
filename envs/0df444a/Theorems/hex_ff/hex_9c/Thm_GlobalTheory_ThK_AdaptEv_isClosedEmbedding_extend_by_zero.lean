-- Prove2me | Theorems.hex_ff.hex_9c.Thm_GlobalTheory_ThK_AdaptEv_isClosedEmbedding_extend_by_zero
-- name    : GlobalTheory.ThK.AdaptEv.isClosedEmbedding_extend_by_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:17:42.147117+00:00
-- url     : https://prove2.me/theorems/ff9c6d8a-d6f7-5202-bee3-972c60d75d0e
-- title:
--   Adapt Ev: is Closed Embedding extend by zero
-- statement:
--   The Adapt Ev construction uses the is Closed Embedding extend by zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatRestrictionAndProduct.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatRestrictionAndProduct.lean#L19-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem GlobalTheory.ThK.AdaptEv.isClosedEmbedding_extend_by_zero {R : Type} [TopologicalSpace R] [Zero R] [T1Space R] {κ ι κ₁ : Type}
    (eq : κ ≃ ι ⊕ κ₁) : IsClosedEmbedding (ext0 (R := R) eq) := by sorry
