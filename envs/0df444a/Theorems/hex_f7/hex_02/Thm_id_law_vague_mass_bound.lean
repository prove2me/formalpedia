-- Prove2me | Theorems.hex_f7.hex_02.Thm_id_law_vague_mass_bound
-- name    : id_law_vague_mass_bound
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:42:46.907022+00:00
-- url     : https://prove2.me/theorems/f7026264-2a52-5dd7-8eb0-9f8d2bc9301e
-- title:
--   Uniform mass bound for rescaled convolution roots on compacts
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb{R}_{\ge 0}$ with a root sequence $(\mu_n)$ of probability measures satisfying $\mu = \mu_n^{*n}$ for every $n \ge 1$. Then the rescaled roots $n \cdot \mu_n$ have uniformly bounded mass on every compact interval away from $0$: for all $0 < a \le b$ there is a constant $C \ge 0$ with $(n \cdot \mu_n)([a, b]) \le C$ for every $n$.
--
--   The estimate is the key input to the vague-compactness argument: on $[a, b]$ the function $1 - e^{-\theta z}$ is bounded below by $1 - e^{-\theta a} > 0$, so the mass on $[a, b]$ is controlled by $n(1 - L_{\mu_n}(\theta))$, which stays bounded because it converges to the finite Laplace exponent $v(\theta)$.
--
--   **Formalization Note** The convolution power is the StochLean recursion `Measure.iteratedConv`; $n \cdot \mu_n$ is the natural-number scalar multiple of the measure.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (a.1)/(d); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5.

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open scoped NNReal ENNReal

theorem id_law_vague_mass_bound
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n) :
    ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (n • μₙ n) (Set.Icc a b) ≤ C := by sorry
