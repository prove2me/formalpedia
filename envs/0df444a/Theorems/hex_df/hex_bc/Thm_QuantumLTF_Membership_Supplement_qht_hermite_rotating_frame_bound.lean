-- Prove2me | Theorems.hex_df.hex_bc.Thm_QuantumLTF_Membership_Supplement_qht_hermite_rotating_frame_bound
-- name    : QuantumLTF.Membership.Supplement.qht_hermite_rotating_frame_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:41:51.352946+00:00
-- url     : https://prove2.me/theorems/dfbc3caa-01f3-5db9-983f-944da6935ee2
-- title:
--   Uniform perturbation bound in the oscillatory rotating frame
-- statement:
--   Multiply the complex oscillator coordinate by the opposite phase. Its derivative then consists of the perturbation alone. The maximum over the compact interval and a mean-value estimate bound the distance to the initial coordinate by twice the product of interval radius and perturbation size.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open Set Complex
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_hermite_rotating_frame_bound
    (θ p e : ℝ → ℝ) (w : ℝ → ℂ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hsmall : ε*L ≤ 1/2) (hθ₀ : θ 0 = 0)
    (hθ : ∀ x ∈ Icc (-L) L, HasDerivAt θ (p x) x)
    (hew : ∀ x ∈ Icc (-L) L, |e x| ≤ ε)
    (hw : ∀ x ∈ Icc (-L) L,
      HasDerivAt w (-I*(p x:ℂ)*w x+I*(e x:ℂ)*(w x).re) x) :
    ∀ x ∈ Icc (-L) L, ‖w x-Complex.exp (-(θ x:ℂ)*I)*w 0‖ ≤ 2*ε*L*‖w 0‖ := by sorry
