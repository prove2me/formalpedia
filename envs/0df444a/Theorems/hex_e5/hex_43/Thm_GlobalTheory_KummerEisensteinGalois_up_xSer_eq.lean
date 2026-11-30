-- Prove2me | Theorems.hex_e5.hex_43.Thm_GlobalTheory_KummerEisensteinGalois_up_xSer_eq
-- name    : GlobalTheory.KummerEisensteinGalois.up_xSer_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:53.150807+00:00
-- url     : https://prove2.me/theorems/e5436dfa-1ed8-4114-a8f1-cf877de68d6b
-- title:
--   Kummer Eisenstein Galois: up x Ser eq
-- statement:
--   The Kummer Eisenstein Galois construction uses the up x Ser eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L260-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L260-L281

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois
open GlobalTheory.KummerEisensteinGalois.UpSplit

theorem GlobalTheory.KummerEisensteinGalois.up_xSer_eq : ∀ (p : ℕ) [Fact p.Prime] (N m k : ℕ) (K : Type) [Field K] [CharZero K]
    (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K), IsPrimitiveRoot ζ (N * p ^ m) → 0 < N → ¬ p ∣ N →
    1 ≤ m → 3 ≤ k → ∀ r : ℕ,
    up p (xSer N p m k ψ x t ζ) r = up p (coPt N p m k ψ x t ζ) r + xSer N p m k ψ (p * x) t ζ r := by sorry
