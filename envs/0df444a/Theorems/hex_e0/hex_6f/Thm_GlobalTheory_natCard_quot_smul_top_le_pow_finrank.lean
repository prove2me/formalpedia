-- Prove2me | Theorems.hex_e0.hex_6f.Thm_GlobalTheory_natCard_quot_smul_top_le_pow_finrank
-- name    : GlobalTheory.natCard_quot_smul_top_le_pow_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:21.495708+00:00
-- url     : https://prove2.me/theorems/e06fb3e3-578f-4d28-80e0-dde9150afe5e
-- title:
--   Global Theory: nat Card quot smul top le pow finrank
-- statement:
--   The Global Theory construction uses the nat Card quot smul top le pow finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCardQuotSmulTopLePowFinrank.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCardQuotSmulTopLePowFinrank.lean#L25-L44

import Mathlib
import Definitions.hex_5f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.natCard_quot_smul_top_le_pow_finrank : ∀ (E : Type) [Field E] [NumberField E] (La : Type)
    [AddCommGroup La] [Module (𝓞 E) La], Module.Finite (𝓞 E) La → Module.Projective (𝓞 E) La →
    ∀ (I : Ideal (𝓞 E)) (g : ℕ), g.Prime → Ideal.absNorm I = g →
    Finite (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ∧
      Nat.card (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ≤ g ^ Module.finrank (𝓞 E) La := by sorry
