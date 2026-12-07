-- Prove2me | Theorems.hex_ea.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_lattice_tail
-- name    : QuantumLTF.Membership.Supplement.qht_gaussian_lattice_tail
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:45:06.050914+00:00
-- url     : https://prove2.me/theorems/eae45bd4-7557-5947-a2f8-1a2d46aff98c
-- title:
--   Gaussian tails on a one-sided lattice
-- statement:
--   Suppose the absolute values of a complex sequence at positions $R+jh$, with $R,h>0$, are bounded by a Gaussian envelope with prefactor $A$ and exponent $-c(R+jh)^2$. For $A$ nonnegative and $c$ positive the sequence is absolutely summable. Bound its sum by the geometric series with starting value $A$ times the exponential of $-cR^2$ and ratio the exponential of $-2cRh$. The estimate applies to omitted and aliased samples in discrete Fourier transforms of Hermite waves.
-- source:
--   Gaussian sampling estimate for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib

theorem QuantumLTF.Membership.Supplement.qht_gaussian_lattice_tail {A R h c : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hh : 0 < h) (hc : 0 < c)
    (u : ℕ → ℂ) (hu : ∀ j, ‖u j‖ ≤ A*Real.exp (-c*(R+(j:ℝ)*h)^2)) :
    Summable u ∧
      (∑' j, ‖u j‖) ≤ A*Real.exp (-c*R^2)/(1-Real.exp (-2*c*R*h)) := by sorry
