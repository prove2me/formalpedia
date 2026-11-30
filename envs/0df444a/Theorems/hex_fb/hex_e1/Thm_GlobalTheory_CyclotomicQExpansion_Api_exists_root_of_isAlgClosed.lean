-- Prove2me | Theorems.hex_fb.hex_e1.Thm_GlobalTheory_CyclotomicQExpansion_Api_exists_root_of_isAlgClosed
-- name    : GlobalTheory.CyclotomicQExpansion.Api.exists_root_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:46.863916+00:00
-- url     : https://prove2.me/theorems/fbe1b01c-087c-4939-a875-8c279f69e66f
-- title:
--   Api: exists root of is Alg Closed
-- statement:
--   The Api construction uses the exists root of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L158-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L158-L165

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
omit [Algebra ℚ Ω]

theorem GlobalTheory.CyclotomicQExpansion.Api.exists_root_of_isAlgClosed [IsAlgClosed Ω] (ε : Ω →+* ℂ) {q : ℕ} (hq : 0 < q) :
    ∃ ζ : Ω, ε ζ = Complex.exp (2 * Real.pi * Complex.I / q) := by sorry
