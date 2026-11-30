-- Prove2me | Theorems.hex_f8.hex_7d.Thm_GlobalTheory_rankin_convolution_coeff_of_squareSupported
-- name    : GlobalTheory.rankin_convolution_coeff_of_squareSupported
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:47.150515+00:00
-- url     : https://prove2.me/theorems/f87d7e54-06d3-4d98-857c-91cda6f1a0f8
-- title:
--   Global Theory: rankin convolution coeff of square Supported
-- statement:
--   The Global Theory construction uses the rankin convolution coeff of square Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinConvolutionCoeff.lean#L6-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinConvolutionCoeff.lean#L6-L92

import Mathlib
import Definitions.hex_5e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinConvolutionCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory

theorem GlobalTheory.rankin_convolution_coeff_of_squareSupported (e : ℕ) (χ ψ θ g b z : ℕ → ℂ)
    (hψ : ∀ m n, ψ (m * n) = ψ m * ψ n) (hθ : ∀ m n, θ (m * n) = θ m * θ n)
    (hg : ∀ m n : ℕ, 0 < m → 0 < n → g m * g n = ∑ δ ∈ (Nat.gcd m n).divisors, χ δ * (δ : ℂ) ^ (2 * e) * g (m * n / δ ^ 2))
    (hb : ∀ n, n ≠ 0 → b n = ∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ (e - 1) * θ p.2)
    (hz : ∀ a, z a = if Nat.sqrt a * Nat.sqrt a = a then χ (Nat.sqrt a) * ψ (Nat.sqrt a) * θ (Nat.sqrt a) * (Nat.sqrt a : ℂ) ^ (3 * e - 1) else 0)
    (n : ℕ) (hn : n ≠ 0) :
    LSeries.convolution (fun n : ℕ => ψ n * (n : ℂ) ^ (e - 1) * g n) (fun n : ℕ => θ n * g n) n
      = LSeries.convolution z (fun n : ℕ => g n * b n) n := by sorry
