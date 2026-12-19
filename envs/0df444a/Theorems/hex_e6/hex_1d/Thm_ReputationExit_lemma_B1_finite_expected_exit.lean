-- Prove2me | Theorems.hex_e6.hex_1d.Thm_ReputationExit_lemma_B1_finite_expected_exit
-- name    : ReputationExit.lemma_B1_finite_expected_exit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:57.01539+00:00
-- url     : https://prove2.me/theorems/e61def7e-23ad-5559-9c01-d36c4f4532a4
-- title:
--   Finite expected exit time: normalized discounted payoffs vanish as $\delta\to1$
-- statement:
--   This formalizes the parenthetical criterion in the paragraph introducing Lemma B.1 of Luo, *Reputation in the Shadow of Exit* (Supplemental Appendix B.1, p. 38): "when the game has endogenous exit, so long as exit occurs with high enough probability, the average stream of payoffs will be zero for 'most' periods (i.e. if the expected exit time is finite), so normalized payoffs will vanish as players get extremely patient."
--
--   Let $(f_t)_{t\ge0}\subset[0,1]$ be the per-period survival (non-exit) probabilities, so that
--   $$P_t=\prod_{s=0}^{t}f_s$$
--   is the probability that play continues through period $t$. Let $(v_t)$ be stage payoffs bounded by $|v_t|\le B$; they may be signed. Assume the expected exit time is finite:
--   $$\sum_{t=0}^{\infty}P_t<\infty.$$
--   Then the normalized discounted payoff vanishes in the patient limit:
--   $$\lim_{\delta\to1,\ \delta\in(0,1)}(1-\delta)\sum_{t=0}^{\infty}\delta^t v_t\prod_{s=0}^{t}f_s=0.$$
--
--   This is the finite-expected-exit-time form of the observation that Lemma B.1 formalizes. It differs from Lemma B.1, which assumes $\liminf_t f_t<1$, in both directions. Finite expected exit time is compatible with $f_t\to1$ (for instance, $P_t$ of order $t^{-2}$). Conversely, $\liminf_t f_t<1$ does not force a finite expected exit time, since the low-survival periods may be rare. Both conditions lead to the same conclusion: discounted average payoffs are uninformative in the patient limit once exit is likely enough.
--
--   **Formalization Note** The patient limit is taken along `nhdsWithin 1 (Set.Ioo 0 1)`, as in the formal Lemma B.1. The finite-expected-exit-time hypothesis is the summability of $t\mapsto P_t$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.1 (Non-normalized payoffs), p. 38, paragraph before Lemma B.1

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

namespace ReputationExit

open Filter Set

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.1, p. 38, paragraph before Lemma B.1: if the expected exit time is finite, normalized payoffs vanish as δ → 1. -/
theorem lemma_B1_finite_expected_exit (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |v t| ≤ B)
    (hexit : Summable (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s)) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by sorry

end ReputationExit
