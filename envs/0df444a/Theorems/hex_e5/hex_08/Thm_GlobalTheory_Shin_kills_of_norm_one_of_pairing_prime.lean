-- Prove2me | Theorems.hex_e5.hex_08.Thm_GlobalTheory_Shin_kills_of_norm_one_of_pairing_prime
-- name    : GlobalTheory.Shin.kills_of_norm_one_of_pairing_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T14:01:01.722222+00:00
-- url     : https://prove2.me/theorems/e508ec17-53a0-58bc-bfb7-c8246db88b10
-- title:
--   Shin: kills of norm one of pairing prime
-- statement:
--   The Shin construction uses the kills of norm one of pairing prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedVirtualCharacterNormOneSupport.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedVirtualCharacterNormOneSupport.lean#L24-L58

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fd.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetPairingNeZeroStatement
import Definitions.hex_85.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetCharacterOrthZeroStatement
import Definitions.hex_9f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemidirectCharacterExtOfStableStatement
import Definitions.hex_04.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRestrictedCharacterInIsotypicPartStatement
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VirtualCharacterCosetNormOneSingleStatement
import Definitions.hex_dc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedVirtualCharacterNormOneSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.kills_of_norm_one_of_pairing_prime :
    ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (Nat.card Γ).Prime →
      s ≠ 1 → ∀ X ∈ Virt ℂ ℂ (G ⋊[φ] Γ), ∑ᶠ g, X (inl g * inr s) * star (X (inl g * inr s)) = (Nat.card G : ℂ) →
      ∀ Y : G → ℂ, IsChar ℂ ℂ Y → (∀ g, Y (φ s g) = Y g) → ∀ z : ℤ,
      ∑ᶠ g, X (inl g) * star (Y g) = z * (Nat.card G : ℂ) → ¬ ((Nat.card Γ : ℤ) ∣ z) →
      Kills (fun δ => X (inl δ * inr s)) Y := by sorry
