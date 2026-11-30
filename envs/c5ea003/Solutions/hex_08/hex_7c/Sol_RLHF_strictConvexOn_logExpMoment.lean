-- Prove2me | solution 1 for RLHF.strictConvexOn_logExpMoment
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T03:23:04.110693+00:00
-- url     : https://prove2.me/submissions/65cd2383-934d-4727-aca2-4aba17fdc74b

-- Sol generated from NumberTheory/RLHFVarianceCurvature.lean
import Mathlib
import Definitions.hex_78.hex_90.Def_NumberTheory_RLHFLogConvexity
import Definitions.hex_30.hex_71.Def_NumberTheory_RLHFVarianceCurvature
import Theorems.hex_46.hex_e0.Thm_RLHF_deriv_tiltMean
import Theorems.hex_53.hex_de.Thm_RLHF_hasDerivAt_logExpMoment
import Theorems.hex_f8.hex_e2.Thm_RLHF_tiltVar_pos

/-!
# Curvature of the RLHF value curve is the reward variance

The previous cycle proved *midpoint* log-convexity of the RLHF partition function
(`RLHF.expSum_sq_le`, `RLHF.expSum_sq_lt`) by Cauchy–Schwarz, and listed the differential
identity behind it as the first open sub-conjecture: the second derivative of `log Z` should
be the reward variance under the tilted (Gibbs) policy.  This file proves that identity and
harvests it.

Writing `t = 1/β` for the inverse KL temperature and

```
M_k(t) = ∑_y p y · (r y)^k · exp (r y · t)
```

for the exponential moments of the reward model, the main results are:

* `RLHF.hasDerivAt_expMoment` — `M_k' = M_{k+1}`: differentiating the partition function
  raises the moment index.  (Induction-free but genuinely analytic: a finite sum of
  `HasDerivAt`s.)
* `RLHF.hasDerivAt_logExpMoment` — `(log M_0)' = M_1 / M_0 = 𝔼_{π_t}[r]`, the aligned
  expected reward.
* `RLHF.hasDerivAt_tiltMean` and `RLHF.deriv2_logExpMoment_eq_tiltVar` — **the curvature
  identity** `(log M_0)'' = Var_{π_t}(r)`, with `RLHF.tiltVar_eq_sum` exhibiting the
  curvature as an honest sum of squares.
* `RLHF.convexOn_logExpMoment` and `RLHF.strictConvexOn_logExpMoment` — consequently
  `t ↦ log Z(t)` is convex on all of `ℝ`, and *strictly* convex as soon as the reward model
  is non-constant.  This upgrades the midpoint statements of `RLHFLogConvexity` to full
  convexity, and `RLHF.freeEnergy_convex_comb` transports it to the temperature variable:
  the normalized alignment value obeys the annealing inequality for *every* convex
  combination of inverse temperatures, not only the harmonic midpoint.
* `RLHF.tiltMean_monotone`, `RLHF.tiltVar_le_range_sq` and `RLHF.tiltMean_drift_le` — a
  **speed limit for alignment**: the aligned expected reward is monotone in the inverse
  temperature, its rate of increase is the variance, and Popoviciu's inequality caps that
  variance by `(M − m)²/4` for a reward model confined to `[m, M]`, uniformly in the size of
  the response space.
* `RLHF.integral_tiltVar` — the **variance-flow identity**
  `∫_{t₁}^{t₂} Var_{π_t}(r) dt = 𝔼_{π_{t₂}}[r] − 𝔼_{π_{t₁}}[r]`, the exact form of the speed
  limit above.
* `RLHF.convexOn_truncZetaLog` and `RLHF.strictConvexOn_truncZetaLog` — the arithmetic
  shadow: `s ↦ log (∑_{n=1}^{N} n^{-s})` is strictly convex on `ℝ` for `N ≥ 2`, i.e. the
  truncated Riemann zeta function is strictly log-convex in the exponent, and its curvature
  is the variance of `log n` under the truncated zeta distribution
  (`RLHF.truncZeta_curvature_eq_variance`).
-/

open RLHF

open Finset

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-! ## 1. Exponential moments of the reward model -/






/-! ## 2. The tilted policy, its mean reward and its reward variance -/









/-! ## 3. First and second derivatives of the log-partition function -/



theorem deriv_logExpMoment {r p : Ω → ℝ} (hp : ∀ y, 0 < p y) :
    deriv (fun t => Real.log (expMoment 0 r p t)) = tiltMean r p := by
  funext t
  exact (hasDerivAt_logExpMoment hp t).deriv


/-- **The curvature identity.**  `d²/dt² log Z(t) = Var_{π_t}(r)`. -/
theorem deriv2_logExpMoment_eq_tiltVar {r p : Ω → ℝ} (hp : ∀ y, 0 < p y) :
    deriv^[2] (fun t => Real.log (expMoment 0 r p t)) = tiltVar r p := by
  have h : deriv^[2] (fun t => Real.log (expMoment 0 r p t))
      = deriv (deriv (fun t => Real.log (expMoment 0 r p t))) := by
    simp [Function.iterate_succ]
  rw [h, deriv_logExpMoment hp, deriv_tiltMean hp]

/-! ## 4. Full convexity of the value curve -/

theorem differentiable_logExpMoment {r p : Ω → ℝ} (hp : ∀ y, 0 < p y) :
    Differentiable ℝ (fun t => Real.log (expMoment 0 r p t)) :=
  fun t => (hasDerivAt_logExpMoment hp t).differentiableAt

theorem continuous_logExpMoment {r p : Ω → ℝ} (hp : ∀ y, 0 < p y) :
    Continuous (fun t => Real.log (expMoment 0 r p t)) :=
  (differentiable_logExpMoment hp).continuous




/-! ## 5. Monotone alignment and the Popoviciu ceiling on alignment speed -/









/-! ## 6. Arithmetic shadow: strict log-convexity of the truncated zeta function -/













open RLHF in
theorem solution{r p : Ω → ℝ} (hp : ∀ y, 0 < p y) {y₀ z₀ : Ω}
    (hr : r y₀ ≠ r z₀) :
    StrictConvexOn ℝ Set.univ (fun t => Real.log (expMoment 0 r p t)) := by
  refine strictConvexOn_univ_of_deriv2_pos (continuous_logExpMoment hp) ?_
  intro t
  rw [deriv2_logExpMoment_eq_tiltVar hp]
  exact tiltVar_pos hp hr t
