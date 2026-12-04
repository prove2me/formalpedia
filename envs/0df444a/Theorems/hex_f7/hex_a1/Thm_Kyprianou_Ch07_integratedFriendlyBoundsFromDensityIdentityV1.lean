-- Prove2me | Theorems.hex_f7.hex_a1.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromDensityIdentityV1
-- name    : Kyprianou.Ch07.integratedFriendlyBoundsFromDensityIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:04:23.288578+00:00
-- url     : https://prove2.me/theorems/f7a14987-6f93-591e-a99c-9645a9797c7d
-- title:
--   Pointwise integrated friendly bounds from convolution density identity
-- statement:
--   If the integrated positive and reflected negative jump tails have the stated convolution density identity almost everywhere, then for every positive level the positive cross-tail convolution is bounded by the integrated positive jump tail and the negative cross-tail convolution equals the integrated negative jump tail.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.integratedFriendlyBoundsFromDensityIdentityV1 (ν μ A B : Measure ℝ) (e : NNReal)
    (hAE : ∀ᵐ x ∂(volume : Measure ℝ),
      (if 0 < x then ∫⁻ z, ENNReal.ofReal (z-x) ∂A else 0) +
        (if 0 < -x then ∫⁻ z, ENNReal.ofReal (z+x) ∂B else 0) =
      (e:ENNReal)*(if 0 < x then ν (Ioi x) else 0) +
        lconvolution
          (fun x => if 0 < x then ν (Ioi x) else 0)
          (fun x => if 0 < -x then μ (Ioi (-x)) else 0) volume x) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
        (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
      (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
        (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by sorry
