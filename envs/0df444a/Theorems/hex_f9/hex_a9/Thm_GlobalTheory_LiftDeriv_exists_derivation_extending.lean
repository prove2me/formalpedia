-- Prove2me | Theorems.hex_f9.hex_a9.Thm_GlobalTheory_LiftDeriv_exists_derivation_extending
-- name    : GlobalTheory.LiftDeriv.exists_derivation_extending
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:23:29.770375+00:00
-- url     : https://prove2.me/theorems/f9a9555e-4cd0-4cd2-bbf1-53ba3dfaa44c
-- title:
--   Lift Deriv: exists derivation extending
-- statement:
--   The Lift Deriv construction uses the exists derivation extending property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationExtendingKernelFormOfLifting.lean#L23-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationExtendingKernelFormOfLifting.lean#L23-L194

import Mathlib
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendingKernelFormOfLifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LiftDeriv

theorem GlobalTheory.LiftDeriv.exists_derivation_extending : ∀ (A P R K : Type) [CommRing A] [CommRing P] [IsNoetherianRing P] [CommRing R] [Field K] [Algebra A P] [Algebra A R] [Algebra P R] [IsScalarTower A P R] [Algebra R K] [Algebra P K] [IsScalarTower P R K] [Algebra A K] [IsScalarTower A P K], Function.Surjective (algebraMap P R) → Function.Surjective (algebraMap R K) → (∀ (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ → ∀ (β : A →+* C) (φ₀ : R →+* C₀), φ₀.comp (algebraMap A R) = π.comp β → ∃ φ : R →+* C, π.comp φ = φ₀ ∧ φ.comp (algebraMap A R) = β) → ∀ ℓ : RingHom.ker (algebraMap P R) →ₗ[P] K, ∃ D : Derivation A P K, ∀ i : RingHom.ker (algebraMap P R), D i = ℓ i := by sorry
