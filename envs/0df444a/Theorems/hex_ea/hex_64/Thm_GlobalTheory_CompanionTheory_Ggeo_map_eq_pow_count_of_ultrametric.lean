-- Prove2me | Theorems.hex_ea.hex_64.Thm_GlobalTheory_CompanionTheory_Ggeo_map_eq_pow_count_of_ultrametric
-- name    : GlobalTheory.CompanionTheory.Ggeo.map_eq_pow_count_of_ultrametric
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:09.972093+00:00
-- url     : https://prove2.me/theorems/ea64a17a-b7a0-55f9-b270-5ece5130899d
-- title:
--   Ggeo: map eq pow count of ultrametric
-- statement:
--   The Ggeo construction uses the map eq pow count of ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonarchValuationOfPrime.lean#L100-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonarchValuationOfPrime.lean#L100-L148

import Mathlib
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.map_eq_pow_count_of_ultrametric :
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (μ : R →*₀ ℝ) (a : R), a ≠ 0 →
      (∀ x, 0 ≤ μ x) → (∀ x, μ x ≤ 1) → (∀ x y, μ (x + y) ≤ max (μ x) (μ y)) →
      μ a < 1 → μ a ≠ 0 →
      ∃ (P : Ideal R) (c : ℝ), P.IsPrime ∧ P ≠ ⊥ ∧ a ∈ P ∧ 0 < c ∧
        ∀ x : R, x ≠ 0 → μ x = c ^ (normalizedFactors (Ideal.span {x})).count P := by sorry
