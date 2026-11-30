-- Prove2me | Theorems.hex_eb.hex_ff.Thm_GlobalTheory_T_henselian_norm_lift
-- name    : GlobalTheory.T.henselian_norm_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:28:53.521508+00:00
-- url     : https://prove2.me/theorems/ebff4880-daeb-4b26-9d9a-aa1961774d8a
-- title:
--   T: henselian norm lift
-- statement:
--   The T construction uses the henselian norm lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianNormLift.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianNormLift.lean#L6-L7

import Mathlib
import Definitions.hex_4f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistOkAll
import Mathlib
import Definitions.hex_83.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianNormLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.henselian_norm_lift : ∀ (A : Type) [CommRing A] (I : Ideal A) [HenselianRing A I] (τ : A →+* A), (∀ a, τ (τ a) = a) → IsUnit (2 : A) → (∀ a ∈ I, τ a ∈ I) → ∀ a t₀ : A, IsUnit a → τ a = a → IsUnit t₀ → t₀ * τ t₀ - a ∈ I → ∃ t : A, IsUnit t ∧ t * τ t = a := by sorry
