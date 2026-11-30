-- Prove2me | Theorems.hex_f6.hex_df.Thm_GlobalTheory_AlgEquivTrivialPowerCongruence_algEquiv_eq_one
-- name    : GlobalTheory.AlgEquivTrivialPowerCongruence.algEquiv_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:29.020733+00:00
-- url     : https://prove2.me/theorems/f6df02e9-0aef-406f-a313-ebb9ccb5b0d4
-- title:
--   Alg Equiv Trivial Power Congruence: alg Equiv eq one
-- statement:
--   The Alg Equiv Trivial Power Congruence construction uses the alg Equiv eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemPowSucc.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemPowSucc.lean#L37-L73

import Mathlib
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgEquivTrivialPowerCongruence

theorem GlobalTheory.AlgEquivTrivialPowerCongruence.algEquiv_eq_one (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Algebra A B] (Q : Ideal B) (ρ : B ≃ₐ[A] B) (m : ℕ) (hQ : Q ≠ ⊤) (hm : IsUnit (m : B))
    (hρ : ρ ^ m = 1) (h0 : ∀ x : B, ρ x - x ∈ Q) (h1 : ∀ x ∈ Q, ρ x - x ∈ Q ^ 2) :
    ρ = 1 := by sorry
