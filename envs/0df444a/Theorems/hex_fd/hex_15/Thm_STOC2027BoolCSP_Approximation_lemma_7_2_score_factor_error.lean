-- Prove2me | Theorems.hex_fd.hex_15.Thm_STOC2027BoolCSP_Approximation_lemma_7_2_score_factor_error
-- name    : STOC2027BoolCSP.Approximation.lemma_7_2_score_factor_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:54:47.883219+00:00
-- url     : https://prove2.me/theorems/fd150ade-01cb-47bd-896a-23bf5e5ae59e
-- title:
--   Lemma 7.2 (analytic part): $\|\tilde A-H^{1/2}\|_{op}\le\mu$ for the explicit score factor
-- statement:
--   Let $k\ge5$, $m=k+1$ and $\delta=\pi/m$. Let $B$ be a rational $N\times N$ matrix that is positive semidefinite with unit diagonal, let $0<\mu\le1$ be rational, and let $\tilde A=s\,P_L$ be the explicit rational score factor (definition `STOC2027BoolCSP_Approximation_ScoreFactor`). With
--   $$H=\delta B+(1-\delta)I_N,$$
--   $$\bigl\|\tilde A-H^{1/2}\bigr\|_{op}\ \le\ \mu,$$
--   where $H^{1/2}$ is the positive semidefinite square root and $\|\cdot\|_{op}$ the Euclidean operator norm.
--
--   This is the accuracy assertion of Lemma 7.2. It combines three estimates of the source: $\|H'^{1/2}-H^{1/2}\|_{op}\le\mu/4$ for the approximation $p$ of $\pi$; the binomial-series bound $\|\sqrt N P_L-H'^{1/2}\|_{op}\le3N^{3/2}e^{-(L+1)/(3N)}$, using that the spectrum of $X=I-H'/N$ lies in $[0,1-\frac1{3N}]$; and the error of the rational approximation of $\sqrt N$. The case $N=0$ is included.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.2, Lemma 7.2 and its proof, printed pp. 14-15

import Mathlib
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor

namespace STOC2027BoolCSP.Approximation

/-- Lemma 7.2, analytic part (printed p. 14): for `k ≥ 5`, every rational `N × N` matrix `B` that
is positive semidefinite with unit diagonal and every rational `0 < μ ≤ 1`, the explicit rational
score factor satisfies `‖Ã − H^{1/2}‖_op ≤ μ`, `H = δB + (1 − δ)I_N`, `δ = π/(k+1)`. -/
theorem lemma_7_2_score_factor_error (k : ℕ) (hk : 5 ≤ k) (N : ℕ)
    (B : Matrix (Fin N) (Fin N) ℚ) (hB : (ratToReal B).PosSemidef) (hdiag : ∀ i, B i i = 1)
    (μ : ℚ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    opNorm (ratToReal (scoreFactor k N B μ) - psdSqrt (scoreCov k (ratToReal B))) ≤ μ := by sorry

end STOC2027BoolCSP.Approximation
