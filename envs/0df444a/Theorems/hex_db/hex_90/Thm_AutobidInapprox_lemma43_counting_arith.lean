-- Prove2me | Theorems.hex_db.hex_90.Thm_AutobidInapprox_lemma43_counting_arith
-- name    : AutobidInapprox.lemma43_counting_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:48:10.17475+00:00
-- url     : https://prove2.me/theorems/db9059bb-e7b2-548f-8714-9956e9f2ce7c
-- title:
--   Lemma 4.3: counting step $|\mathcal T_{\mathrm{sound}}|\ge T(\lambda-2)/\lambda$
-- statement:
--   This is the counting step that ends the proof of Lemma 4.3 (p. 32). It is proved for both thresholds that appear in the source.
--
--   Let $\lambda,M,K>0$ and $\sigma=|\Sigma|>1$, and let $f=|\mathcal T_{\mathrm{sound},i}|/T$ be the fraction of sound rounds. Equation (15) bounds the average second-highest multiplier by $1+2M\sigma/K$. Rounds outside $\mathcal T_{\mathrm{sound},i}$ contribute more than the threshold, and sound rounds contribute at least $1$.
--
--   1. With the threshold of the **statement** of Lemma 4.3, $\lambda M\sigma/K+1$:
--   $$\Bigl(\frac{\lambda M\sigma}{K}+1\Bigr)(1-f)+f\le\frac{2M\sigma}{K}+1\ \Longrightarrow\ f\ge\frac{\lambda-2}{\lambda}.$$
--   2. With the threshold printed in the **proof's display**, $\lambda M(\sigma-1)/K+1$, the same reasoning gives only
--   $$\Bigl(\frac{\lambda M(\sigma-1)}{K}+1\Bigr)(1-f)+f\le\frac{2M\sigma}{K}+1\ \Longrightarrow\ f\ge1-\frac{2\sigma}{\lambda(\sigma-1)},$$
--   which is weaker than $(\lambda-2)/\lambda$ by the factor $\sigma/(\sigma-1)$.
--
--   So the factor $(|\Sigma|-1)$ in the display is a typo for $|\Sigma|$. The platform's `lemma_4_3` correctly uses the threshold $\lambda M|\Sigma|/K+1$.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, proof of Lemma 4.3, p. 32 (PDF p. 34): display after (15) and 'This implies |T_sound,i| >= T(lambda-2)/lambda'; statement of Lemma 4.3, p. 19.

import Mathlib

namespace AutobidInapprox
theorem lemma43_counting_arith (lam M K σ f : ℝ) (hlam : 0 < lam) (hM : 0 < M) (hK : 0 < K)
    (hσ : 1 < σ) :
    ((lam * M * σ / K + 1) * (1 - f) + f ≤ 2 * M * σ / K + 1 → (lam - 2) / lam ≤ f) ∧
    ((lam * M * (σ - 1) / K + 1) * (1 - f) + f ≤ 2 * M * σ / K + 1 →
      1 - 2 * σ / (lam * (σ - 1)) ≤ f) := by
  sorry
end AutobidInapprox
