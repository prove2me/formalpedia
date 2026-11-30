-- Prove2me | Theorems.hex_e2.hex_21.Thm_GlobalTheory_FinRedTensor_formallyUnramified_int_of_finite_isReduced
-- name    : GlobalTheory.FinRedTensor.formallyUnramified_int_of_finite_isReduced
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:38.587908+00:00
-- url     : https://prove2.me/theorems/e2215a0f-2b46-5664-bc99-11eff6b69100
-- title:
--   Fin Red Tensor: formally Unramified int of finite is Reduced
-- statement:
--   The Fin Red Tensor construction uses the formally Unramified int of finite is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReduced.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReduced.lean#L20-L31

import Mathlib
import Definitions.hex_e4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRedTensor

theorem GlobalTheory.FinRedTensor.formallyUnramified_int_of_finite_isReduced (A : Type) [CommRing A] [Finite A]
    [IsReduced A] : Algebra.FormallyUnramified ℤ A := by sorry
