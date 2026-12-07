-- Prove2me | Theorems.hex_f9.hex_21.Thm_id_law_laplace_iteratedConv
-- name    : id_law_laplace_iteratedConv
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:42:48.721576+00:00
-- url     : https://prove2.me/theorems/f921b107-bb24-5f6e-a601-2e3c661bb6b1
-- title:
--   Laplace transform of an iterated convolution power
-- statement:
--   For a probability measure $\rho$ on $\mathbb{R}_{\ge 0}$, the Laplace transform of its $n$-fold convolution power is the $n$-th power of its Laplace transform: with $L_\rho(\theta) = \int e^{-\theta z}\,\rho(dz)$,
--
--   $$\int e^{-\theta z}\,(\rho^{*n})(dz) = L_\rho(\theta)^n.$$
--
--   This is the Laplace-side form of the fact that convolution of independent laws multiplies Laplace transforms. It is the input that turns the root sequence $\mu = \mu_n^{*n}$ into the asymptotics $n(1 - L_{\mu_n}(\theta)) \to v(\theta)$.
--
--   **Formalization Note** The convolution power is the StochLean recursion `Measure.iteratedConv`; the Laplace transform is an extended-nonnegative integral of `ENNReal.ofReal (Real.exp (-theta * z))`.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (a.1)/(d); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5.

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open scoped NNReal ENNReal

theorem id_law_laplace_iteratedConv
    (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (n : ℕ) (θ : ℝ≥0) :
    ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(ρ.iteratedConv n)
      = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂ρ) ^ n := by sorry
