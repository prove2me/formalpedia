-- Prove2me | Theorems.hex_db.hex_77.Thm_GlobalTheory_exists_flat_lift_mod_p_sq
-- name    : GlobalTheory.exists_flat_lift_mod_p_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:38.087408+00:00
-- url     : https://prove2.me/theorems/db77f492-8f4d-45fa-abe5-c0202764a45c
-- title:
--   Global Theory: exists flat lift mod p sq
-- statement:
--   The Global Theory construction uses the exists flat lift mod p sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectField.lean#L27-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectField.lean#L27-L69

import Mathlib
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectField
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
open GlobalTheory

theorem GlobalTheory.exists_flat_lift_mod_p_sq : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectField k], ∃ (Λ : Type) (_ : CommRing Λ) (π : Λ →+* k), Function.Surjective π ∧
      RingHom.ker π = Ideal.span {(p : Λ)} ∧ (p : Λ) ^ 2 = 0 ∧
      ∀ x : Λ, (p : Λ) * x = 0 → x ∈ Ideal.span {(p : Λ)} := by sorry
