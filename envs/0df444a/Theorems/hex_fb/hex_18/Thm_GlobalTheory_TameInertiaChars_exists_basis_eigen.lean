-- Prove2me | Theorems.hex_fb.hex_18.Thm_GlobalTheory_TameInertiaChars_exists_basis_eigen
-- name    : GlobalTheory.TameInertiaChars.exists_basis_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:29:47.673458+00:00
-- url     : https://prove2.me/theorems/fb18c788-809c-4eee-a2c6-371a691f1b35
-- title:
--   Tame Inertia Chars: exists basis eigen
-- statement:
--   The Tame Inertia Chars construction uses the exists basis eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharsOfTameLpDim.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharsOfTameLpDim.lean#L10-L25

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharsOfTameLpDim
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TameInertiaChars

theorem GlobalTheory.TameInertiaChars.exists_basis_eigen {n : ℕ} {Γ : Type} (f : Γ → Module.End ℂ (Fin n → ℂ))
    (hs : ∀ g, (f g).IsSemisimple) (hc : ∀ g k, Commute (f g) (f k)) :
    ∃ B : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ j g, ∃ c : ℂ, f g (B j) = c • B j := by sorry
