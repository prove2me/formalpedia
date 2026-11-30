-- Prove2me | Theorems.hex_fa.hex_ef.Thm_IDPDilation_theorem_2_log_estimate
-- name    : IDPDilation.theorem_2_log_estimate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:56:18.998823+00:00
-- url     : https://prove2.me/theorems/faefa199-39bc-5a78-8f48-f1a178f95015
-- title:
--   Theorem 2 of [Lig26]: $\log((1+2s\Delta)\|u-l\|_\infty)\le2+\log s+\log\Delta+L$
-- statement:
--   Let $s,\Delta,D\ge1$ be real numbers (in the application $s$ is the number of second-stage variables per brick, $\Delta$ the coefficient bound, and $D=\|u-l\|_\infty$). Then
--
--   $$\log_2\big((1+2s\Delta)D\big)\le2+\log_2s+\log_2\Delta+\log_2D .$$
--
--   In the proof of Theorem 2 of [Lig26] the optimisation oracle is called on boxes of side $\sigma=(1+2U)\|u-l\|_\infty$ with $U=s\Delta$, and its running time depends on $\log\sigma$. This estimate is the step $\log((1+2s\Delta)\|u-l\|_\infty)=O(\log s+\log\Delta+L)$ in the final running-time computation, with explicit constant.
--
--   **Formalization Note** Logarithms are `Real.logb 2`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 23, proof of Theorem 2: '... L·n·(t∆)^{O(t^2)}·s log(s)·log((1 + 2s∆)∥u − l∥∞) + ... = ... L·n·(t∆)^{O(t^2)}·s log(s)·(log(s) + log(∆) + L)', where L = log max_i ∥u_i − l_i∥∞.

import Mathlib

namespace IDPDilation

theorem theorem_2_log_estimate (s Δ D : ℝ) (hs : 1 ≤ s) (hΔ : 1 ≤ Δ) (hD : 1 ≤ D) :
    Real.logb 2 ((1 + 2 * s * Δ) * D) ≤ 2 + Real.logb 2 s + Real.logb 2 Δ + Real.logb 2 D := by sorry

end IDPDilation
