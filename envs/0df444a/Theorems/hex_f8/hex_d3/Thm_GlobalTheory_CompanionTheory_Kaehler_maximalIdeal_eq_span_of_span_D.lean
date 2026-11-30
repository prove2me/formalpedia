-- Prove2me | Theorems.hex_f8.hex_d3.Thm_GlobalTheory_CompanionTheory_Kaehler_maximalIdeal_eq_span_of_span_D
-- name    : GlobalTheory.CompanionTheory.Kaehler.maximalIdeal_eq_span_of_span_D
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:27.561011+00:00
-- url     : https://prove2.me/theorems/f8d380c5-34e6-5434-b9c0-ebb00fafbf15
-- title:
--   Kaehler: maximal Ideal eq span of span D
-- statement:
--   The Kaehler construction uses the maximal Ideal eq span of span D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerDifferentialsSpanLocal.lean#L40-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerDifferentialsSpanLocal.lean#L40-L101

import Mathlib
import Definitions.hex_4d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerDifferentialsSpanLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Kaehler

theorem GlobalTheory.CompanionTheory.Kaehler.maximalIdeal_eq_span_of_span_D :
    ∀ (S B : Type) [CommRing S] [Algebra ℚ S] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra ℂ B] (ψ : S →+* B) (φ : S →+* ℂ),
    (∀ s, ψ s - algebraMap ℂ B (φ s) ∈ IsLocalRing.maximalIdeal B) →
    ∀ (T : Set S), IsLocalRing.maximalIdeal B = Ideal.span ((fun s => ψ s - algebraMap ℂ B (φ s)) '' T) →
    ∀ (n : ℕ) (z : Fin n → S),
    Submodule.span S (Set.range fun i => KaehlerDifferential.D ℚ S (z i)) = ⊤ →
    IsLocalRing.maximalIdeal B = Ideal.span (Set.range fun i => ψ (z i) - algebraMap ℂ B (φ (z i))) := by sorry
