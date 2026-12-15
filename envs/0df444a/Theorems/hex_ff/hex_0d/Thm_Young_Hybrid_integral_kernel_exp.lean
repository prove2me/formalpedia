-- Prove2me | Theorems.hex_ff.hex_0d.Thm_Young_Hybrid_integral_kernel_exp
-- name    : Young.Hybrid.integral_kernel_exp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.985569+00:00
-- url     : https://prove2.me/theorems/ff0dbcfc-4f91-526b-a13e-9d79cf9525c4
-- title:
--   Fourier transform of the Gaussian kernel
-- statement:
--   $\int  e^{-\pi  t^2/T^2} e^{i u t} dt = T e^{-T^2 u^2/(4\pi )}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L23-L46

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.integral_kernel_exp {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ t : ℝ, cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + (u * I) * t + 0) =
      T * cexp (-((T ^ 2 * u ^ 2 / (4 * Real.pi) : ℝ) : ℂ)) := by sorry
