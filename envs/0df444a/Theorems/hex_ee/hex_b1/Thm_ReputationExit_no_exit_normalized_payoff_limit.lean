-- Prove2me | Theorems.hex_ee.hex_b1.Thm_ReputationExit_no_exit_normalized_payoff_limit
-- name    : ReputationExit.no_exit_normalized_payoff_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:10.136222+00:00
-- url     : https://prove2.me/theorems/eeb1c3bc-be06-517c-972b-60d05db51160
-- title:
--   Without exit, normalized discounted payoffs converge to the average payoff
-- statement:
--   This is the benchmark observation that opens Supplemental Appendix B.1 of Luo, *Reputation in the Shadow of Exit* (p. 38): "Intuitively, without exit, the stream of normalized discounted payoffs converges to the average payoff as $\delta\to1$." Lemma B.1 then contrasts it with the game with exit, where normalized payoffs vanish.
--
--   Let $(v_t)_{t\ge0}$ be a stream of real stage payoffs with no exit (every period is played), bounded in the sense that $|v_t|\le B$ for all $t$. Assume the long-run average payoff exists:
--   $$\lim_{n\to\infty}\frac1n\sum_{t=0}^{n-1}v_t=L.$$
--   Then the normalized discounted payoff converges to the same average as the players become patient:
--   $$\lim_{\delta\to1^-}(1-\delta)\sum_{t=0}^{\infty}\delta^t v_t=L.$$
--
--   This is the Abelian (Cesàro-implies-Abel) theorem for bounded sequences. It makes precise the sense in which normalized discounted payoffs are average payoffs in the game without exit, which is the comparison that Lemma B.1 shows breaks down once exit occurs with positive probability.
--
--   **Formalization Note** The limit $\delta\to1^-$ is taken along the left neighbourhood filter `𝓝[<] 1`. The series is a `tsum`; it converges for every $\delta\in[0,1)$ because the payoffs are bounded. The average-payoff hypothesis is stated with $n^{-1}$, so the value at $n=0$ is irrelevant.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.1 (Non-normalized payoffs), p. 38, first paragraph

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
open Filter Topology

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.1, p. 38: without exit, the stream of normalized discounted payoffs converges to the average payoff as δ → 1. -/
theorem no_exit_normalized_payoff_limit (v : ℕ → ℝ) (B L : ℝ) (hB : ∀ t, |v t| ≤ B)
    (hc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, v t) atTop (𝓝 L)) :
    Tendsto (fun δ : ℝ => (1 - δ) * ∑' t, δ ^ t * v t) (𝓝[<] 1) (𝓝 L) := by sorry

end ReputationExit
