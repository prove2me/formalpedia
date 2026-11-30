-- Prove2me | Theorems.hex_fb.hex_17.Thm_GlobalTheory_GensModNsmul_exists_gens_mod_nsmul
-- name    : GlobalTheory.GensModNsmul.exists_gens_mod_nsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:32.206822+00:00
-- url     : https://prove2.me/theorems/fb17f246-1205-40b1-9d31-cc54478a15a3
-- title:
--   Gens Mod Nsmul: exists gens mod nsmul
-- statement:
--   The Gens Mod Nsmul construction uses the exists gens mod nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGensModNsmulOfFgNumberField.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGensModNsmulOfFgNumberField.lean#L81-L92

import Mathlib
import Definitions.hex_b6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensModNsmulOfFgNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.GensModNsmul

theorem GlobalTheory.GensModNsmul.exists_gens_mod_nsmul (E : Type) [Field E] [NumberField E] (r M : ℕ)
    (Λ : Submodule (𝓞 E) (Fin r → E)) (hM : 1 ≤ M) (hΛ : Λ.FG) :
    ∃ e : Fin r → Fin r → E, (∀ i, e i ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ o : Fin r → 𝓞 E, ∃ y ∈ Λ, x = ∑ i, o i • e i + M • y := by sorry
