-- Prove2me | Theorems.hex_ff.hex_94.Thm_QSpeedupDepth_theorem_7
-- name    : QSpeedupDepth.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:12.440944+00:00
-- url     : https://prove2.me/theorems/ff94161c-1de3-577c-8f0f-4253051e94c6
-- title:
--   Theorem 7 (p. 23): N-dependent improved bound (corrected: 1 + log N, 1 + log(1/δ))
-- statement:
--   There is an absolute constant $C>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm $A$ and $\delta\in(0,1]$: if $A$ is $\eta$-regular with
--   $$\eta\le 2^{-Cd^2}\,\big(t(1+\ln N)\big)^{-Cd}\,\big(1+\ln(1/\delta)\big)^{-1},$$
--   then $\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}\le\delta$.
--
--   Differences from the source:
--   - correction: log(1/δ) / ln(N/δ) / log N inside the bound → 1 + log(·) (natural log); reason: the printed form is false at the boundary: at N = 1, log N = 0 makes the printed threshold infinite, so the x_1 algorithm (the 1-query algorithm on N = 1 bit with U_1|0⟩ = |1⟩|−⟩ and M_0 = |1,+⟩⟨1,+| computes f(x) = x_1 exactly, with W_1 ≡ 1 and Pr[Acc] = Pr[Rej] = 1/2) qualifies while min{Pr Acc, Pr Rej} = 1/2 > δ for δ < 1/2; for δ ≤ 1/2 and N ≥ 2 the two forms agree up to the absolute constants
--   - reading: 2^{−Ω(d²)}, (·)^{−Ω(d)} → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ > 0 → 0 < δ ≤ 1; reason: for δ ≥ 1 the conclusion is trivial (a probability ≤ 1, or a guarantee on a fraction 1 − δ ≤ 0) and log(1/δ) turns negative
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Theorem 7, p. 23

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Theorem 7** (Theorem 4 with a dependence on `N`; arXiv:2608.19158v1, p. 23). If a `t`-parallel
`d`-round algorithm is `η`-regular with
`η ≤ 2^{−C d²} · (t (1 + ln N))^{−C d} · (1 + ln(1/δ))^{−1}` then `min{Pr[Acc_f], Pr[Rej_f]} ≤ δ`. -/
theorem theorem_7 : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ (2 : ℝ) ^ (-(C * (d : ℝ) ^ 2)) * ((t : ℝ) * (1 + Real.log N)) ^ (-(C * d)) *
        (1 + Real.log (1 / δ))⁻¹ →
      A.deltaAR ≤ δ := by sorry

end QSpeedupDepth
