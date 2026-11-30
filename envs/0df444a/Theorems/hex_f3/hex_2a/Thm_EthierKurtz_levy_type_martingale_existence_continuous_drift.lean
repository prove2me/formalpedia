-- Prove2me | Theorems.hex_f3.hex_2a.Thm_EthierKurtz_levy_type_martingale_existence_continuous_drift
-- name    : EthierKurtz.levy_type_martingale_existence_continuous_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:09:59.737339+00:00
-- url     : https://prove2.me/theorems/f32a5ffc-fda4-4670-b113-90c811ef461c
-- title:
--   Existence for the Lévy-type martingale problem with continuous drift
-- statement:
--   Let $d\ge1$. Assume:
--
--   1. the covariance field $a(t,x)$ is continuous, bounded and symmetric, with $\langle u,a(t,x)u\rangle>0$ for every $u\ne0$;
--   2. the drift $b(t,x)$ is **continuous** and bounded;
--   3. for each $(t,x)$, $\nu(t,x,dy)$ is a jump measure with $\int\frac{|y|^2}{1+|y|^2}\nu(t,x,dy)<\infty$, and for every Borel set $\Gamma$ the weighted mass $(t,x)\mapsto\int_\Gamma\frac{|y|^2}{1+|y|^2}\nu(t,x,dy)$ is bounded and continuous;
--   4. $\mu$ is a probability measure on $\mathbb R^d$.
--
--   Then the martingale problem for the Lévy-type operator
--   $$L_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy)$$
--   with initial law $\mu$ has a solution: a jointly measurable process $X$ on some probability space with $X_0\sim\mu$ satisfying `SolvesLevyTypeMartingaleProblem`.
--
--   This is the existence theorem for continuous coefficients. With continuous coefficients, $x\mapsto L_tf(x)$ is continuous, so solutions can be obtained as limits of Markov chain approximations. The case of a merely measurable drift is then reduced to this one using Krylov's estimate.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3 (existence part, pp. 379-380); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209-244; existence for continuous coefficients: Stroock (1975), Section 3 (existence via approximation), cf. Ethier–Kurtz Chapter 4, Theorem 5.4

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_martingale_existence_continuous_drift (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Continuous b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesLevyTypeMartingaleProblem a b ν μ P X := by sorry
