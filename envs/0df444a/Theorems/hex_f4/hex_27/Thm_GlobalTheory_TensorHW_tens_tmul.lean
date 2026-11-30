-- Prove2me | Theorems.hex_f4.hex_27.Thm_GlobalTheory_TensorHW_tens_tmul
-- name    : GlobalTheory.TensorHW.tens_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:22.778972+00:00
-- url     : https://prove2.me/theorems/f427f349-0d75-5497-b1b2-138596521775
-- title:
--   Tensor HW: tens tmul
-- statement:
--   The Tensor HW construction uses the tens tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L263-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L263-L266

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

theorem GlobalTheory.TensorHW.tens_tmul (a₁ : Mat p q →ₗ[ℂ] Module.End ℂ V₁) (a₂ : Mat p q →ₗ[ℂ] Module.End ℂ V₂)
    (Z : Mat p q) (x : V₁) (y : V₂) :
    tensAct a₁ a₂ Z (x ⊗ₜ[ℂ] y) = a₁ Z x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] a₂ Z y := by sorry
