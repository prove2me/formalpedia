-- Prove2me | Theorems.hex_e3.hex_be.Thm_SimpleDynMech_lemma_4
-- name    : SimpleDynMech.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:47.319932+00:00
-- url     : https://prove2.me/theorems/e3bead29-f579-53fe-a30b-cdf2310193ce
-- title:
--   Lemma 4 (corrected: nonempty feasible set) — a monotone optimum with at most k+1 steps exists
-- statement:
--   Let $\mu$ be a finite measure, $J,G_1,\dots,G_k$ continuous linear functionals on $L^1([0,1],\mu)$ and $b_1,\dots,b_k\in\mathbb R$. Consider choosing $h:[0,1]\to[0,1]$ non-decreasing with $G_i(h)\le b_i$ for all $i\in[k]$ so as to maximize $J(h)$. **If this problem has a feasible point**, there is an optimal solution $h^*$ that is a monotone step function with at most $k+1$ steps (a nonnegative combination of $k+1$ single-step functions $\mathbf 1\{a\le x\}$ or $\mathbf 1\{a<x\}$, $a\in[0,1]$); moreover, if $h^*$ has exactly $k+1$ steps (it is not such a combination of $k$ single-step functions), then $h^*(1)=1$.
--
--   Differences from the source:
--   - correction: there is an optimal solution (no assumption that the problem is feasible) → hypothesis hfeas: some h is feasible; reason: with an empty feasible set no optimal solution exists (k = 1, G_1(h) = ∫ h dμ, b_1 = −1), so the printed claim fails; the proof (p. 16) starts from an optimal h*; only the empty-feasible-set case is excluded (DISPROOF.md)
--   - reading: linear, continuous, and bounded operators J, G_i → continuous linear functionals Lp ℝ 1 (μ.restrict (Icc 0 1)) →L[ℝ] ℝ, applied to the L¹ class of h, for a finite measure μ; reason: the proof (p. 16) assumes continuity of J, G_i as functions from L¹([0,1], μ) into ℝ for a finite measure μ
--   - reading: monotone step function with at most k+1 steps; exactly k+1 steps → HasAtMostSteps (k+1): a nonnegative combination of k+1 single-step functions 1{a ≤ x} / 1{a < x}, a ∈ [0,1], on [0,1]; HasExactlySteps (k+1): at most k+1 and not at most k; reason: the proof (p. 16) builds h* as a combination of single-step functions from H and counts steps as its nonzero coefficients
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Lemma 4, p. 15

import Mathlib
import Definitions.hex_f7.hex_21.Def_SimpleDynMech_StepFunctions

namespace SimpleDynMech

open MeasureTheory Set

/-- **Lemma 4** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms,
arXiv:2410.11738v1, Lemma 4, p. 15; proof p. 16). Consider choosing `h : [0,1] → [0,1]` that
maximizes a linear, continuous, bounded operator `J(h)` under the constraints that `h` is
non-decreasing and `G_i(h) ≤ b_i`, `i ∈ [k]`, for linear, continuous, bounded `G_1, …, G_k` and
constants `b_1, …, b_k`. There is an optimal solution `h*` that is a monotone step function with
at most `k + 1` steps. Moreover, if it has exactly `k + 1` steps, then `h*(1) = 1`.

**Formalization Note.**
* As in the proof (p. 16), `J` and `G_i` are continuous linear functionals on `L¹([0,1], μ)` for a
  finite measure `μ`; `h` enters through its class `toL1 (μ.restrict (Icc 0 1)) h`.
* Correction: the problem is assumed to have a feasible point (`hfeas`). Without it there is no
  optimal solution (e.g. `k = 1`, `G_1(h) = ∫ h dμ`, `b_1 = −1`), and the printed claim fails;
  only the empty-feasible-set case is excluded.
* "Optimal": feasible, and `J(h) ≤ J(h*)` for every feasible `h`.
* Steps: `HasAtMostSteps (k+1) h*` (a nonnegative combination of `k + 1` single-step functions
  `1{a ≤ x}`, `1{a < x}`, `a ∈ [0,1]`, on `[0,1]`), and "exactly `k + 1` steps" is
  `HasExactlySteps (k+1) h*` (not representable with `k`). The two claims are about the same
  `h*`. -/
theorem lemma_4 (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ)
    (J : Lp ℝ 1 (μ.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ)
    (G : Fin k → Lp ℝ 1 (μ.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (b : Fin k → ℝ)
    (hfeas : ∃ h : ℝ → ℝ, IsL4Feasible μ G b h) :
    ∃ hstar : ℝ → ℝ, IsL4Feasible μ G b hstar ∧
      (∀ h : ℝ → ℝ, IsL4Feasible μ G b h →
        J (toL1 (μ.restrict (Icc (0 : ℝ) 1)) h) ≤ J (toL1 (μ.restrict (Icc (0 : ℝ) 1)) hstar)) ∧
      HasAtMostSteps (k + 1) hstar ∧
      (HasExactlySteps (k + 1) hstar → hstar 1 = 1) := by sorry

end SimpleDynMech
