-- Prove2me | Theorems.hex_fd.hex_21.Thm_MetricTSPSublinear_claim_9_11
-- name    : MetricTSPSublinear.claim_9_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:23:46.392778+00:00
-- url     : https://prove2.me/theorems/fd212ccf-fc99-5f00-aca4-101cef9bd7ae
-- title:
--   Claim 9.11: $\tau/2-\varepsilon\widehat M\le\widehat\tau\le\tau$ from (15)
-- statement:
--   **Claim 9.11** of Azarmehr–Behnezhad: the final estimate $\widehat\tau$ of the fractional-cover cost satisfies
--   $$
--   \frac{\tau}{2}-\varepsilon\widehat M\;\le\;\widehat\tau\;\le\;\tau,
--   $$
--   given the moment bounds (15) on $Z$ and the concentration of the empirical average $\widehat Z$.
--
--   **Setting.**
--
--   1. $\mu=\mu(G)\ge0$ is the maximum matching size of the bipartite double cover $G$ of the union of the conflict graphs.
--   2. $\sigma>0$ is the segment length, and $\tau=\frac{\sigma}{2}\mu$ is the total fractional-cover cost.
--   3. $\widehat M\ge0$ is the MST estimate, $\varepsilon\ge0$, and $U^*=2\widehat M/\sigma$ bounds the total number of segments.
--   4. $Z=|N(I)|+2\widehat\mu_H$ is the quantity computed in one execution of the peeling and RGMM phases, $E[Z]$ is its expectation, and $\widehat Z$ is the average over independent executions.
--
--   The estimate is
--   $$
--   \widehat\tau=\frac{\sigma}{4}\max\Big\{0,\ \widehat Z-\frac{\varepsilon U^*}{4}\Big\}.
--   $$
--
--   **Claim.** If (15) holds,
--   $$
--   \mu-\frac{5\varepsilon U^*}{4}\;\le\;E[Z]\;\le\;2\mu+\frac{\varepsilon U^*}{8},
--   $$
--   and $|\widehat Z-E[Z]|\le\varepsilon U^*/8$, then $\tau/2-\varepsilon\widehat M\le\widehat\tau\le\tau$.
--
--   This is the "algebraic manipulations" step that turns (15) into the guarantee (13) for $\widehat\tau$ (Claim 9.6), which enters the final estimate $\widehat L\ge L-\tau-4\varepsilon\widehat M$. Inequality (15) itself is supported by the published `claim_9_11_peeling` (the peeling bounds), `discard_step`, and the matching estimator.
--
--   **Formalization Note** $\tau$ is written out as $\frac{\sigma}{2}\mu$ and $U^*$ as $2\widehat M/\sigma$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, definition of the estimate tau-hat, Claim 9.11 and inequality (15) (p.41)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_11 (μ σ Mhat ε EZ Zhat : ℝ) (hμ : 0 ≤ μ) (hσ : 0 < σ) (hM : 0 ≤ Mhat) (hε : 0 ≤ ε)
    (hlow : μ - 5 * (ε * (2 * Mhat / σ)) / 4 ≤ EZ)
    (hup : EZ ≤ 2 * μ + ε * (2 * Mhat / σ) / 8)
    (hconc : |Zhat - EZ| ≤ ε * (2 * Mhat / σ) / 8) :
    σ / 2 * μ / 2 - ε * Mhat ≤ σ / 4 * max 0 (Zhat - ε * (2 * Mhat / σ) / 4) ∧
      σ / 4 * max 0 (Zhat - ε * (2 * Mhat / σ) / 4) ≤ σ / 2 * μ := by sorry

end MetricTSPSublinear
