-- Prove2me | solution 1 for RLHF.tiltVar_pos
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T03:20:31.714976+00:00
-- url     : https://prove2.me/submissions/83c7bcfa-e33d-4eb1-8200-c146870aa459

-- Sol generated from NumberTheory/RLHFVarianceCurvature.lean
import Mathlib
import Definitions.hex_78.hex_90.Def_NumberTheory_RLHFLogConvexity
import Definitions.hex_30.hex_71.Def_NumberTheory_RLHFVarianceCurvature
import Theorems.hex_1b.hex_2c.Thm_RLHF_tiltVar_eq_sum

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



theorem expMoment_zero_pos {r p : Ω → ℝ} (hp : ∀ y, 0 < p y) (t : ℝ) :
    0 < expMoment 0 r p t :=
  Finset.sum_pos (fun y _ => by have := hp y; positivity) univ_nonempty



/-! ## 2. The tilted policy, its mean reward and its reward variance -/









/-! ## 3. First and second derivatives of the log-partition function -/






/-! ## 4. Full convexity of the value curve -/






/-! ## 5. Monotone alignment and the Popoviciu ceiling on alignment speed -/









/-! ## 6. Arithmetic shadow: strict log-convexity of the truncated zeta function -/













open RLHF in
theorem solution{r p : Ω → ℝ} (hp : ∀ y, 0 < p y) {y₀ z₀ : Ω} (hr : r y₀ ≠ r z₀) (t : ℝ) :
    0 < tiltVar r p t := by
  have h0 := expMoment_zero_pos (r := r) hp t
  have hw : ∀ y, 0 < tiltWeight r p t y := by
    intro y; unfold tiltWeight; have := hp y; positivity
  rw [tiltVar_eq_sum hp t]
  have hne : r y₀ ≠ tiltMean r p t ∨ r z₀ ≠ tiltMean r p t := by
    by_contra hc
    push_neg at hc
    exact hr (hc.1.trans hc.2.symm)
  refine Finset.sum_pos' (fun y _ => ?_) ?_
  · have := hw y; positivity
  · rcases hne with h | h
    · refine ⟨y₀, Finset.mem_univ _, ?_⟩
      have hs : r y₀ - tiltMean r p t ≠ 0 := sub_ne_zero.mpr h
      exact mul_pos (hw y₀) (by positivity)
    · refine ⟨z₀, Finset.mem_univ _, ?_⟩
      have hs : r z₀ - tiltMean r p t ≠ 0 := sub_ne_zero.mpr h
      exact mul_pos (hw z₀) (by positivity)
