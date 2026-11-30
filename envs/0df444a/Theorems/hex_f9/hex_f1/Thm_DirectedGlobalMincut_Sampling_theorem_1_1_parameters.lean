-- Prove2me | Theorems.hex_f9.hex_f1.Thm_DirectedGlobalMincut_Sampling_theorem_1_1_parameters
-- name    : DirectedGlobalMincut.Sampling.theorem_1_1_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:15:14.194707+00:00
-- url     : https://prove2.me/theorems/f9f1590f-ecbf-529c-ad71-da9c9eaed1a2
-- title:
--   Parameters of Theorem 1.1: $L=4C/5\le\lambda<4L/3$ and $\lambda/L+2^{-t}(n-1)<3/2$
-- statement:
--   Parameter choices in the proof of Theorem 1.1.
--
--   Let $\lambda>0$ be the rooted minimum cut value and let $C$ be an approximation with $\lambda\le C\le\frac54\lambda$, as produced by Quanrud's algorithm. Set $L=\frac45C$ and $t=\lceil\log_2(16n)\rceil$. Then:
--
--   1. $L\le\lambda<\frac43L$;
--   2. $16n\le2^t$;
--   3. $\displaystyle\frac{\lambda}{L}+2^{-t}(n-1)<\frac32$.
--
--   These are the numerical facts behind the proof of Theorem 1.1. With $q=w/L$, a rooted minimum cut $S^*$ has $q(\delta^{\mathrm{in}}(S^*))=\lambda/L$. After $t$ rounds of Marginal Contraction, the expected number of tree arcs entering $S^*$ is at most $\lambda/L+2^{-t}(n-1)<3/2$, so the final tree $1$-respects $S^*$ with probability greater than $1/2$.
--
--   **Formalization Note** $\lceil\log_2(16n)\rceil$ is `Nat.clog 2 (16 * n)`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Set L = 4C/5, so L <= lambda < 4L/3', 't = ceil(log2(16n))', 'E[X] <= q(delta^-(S*)) + 2^{-t}(n-1) = lambda/L + 2^{-t}(n-1) < 3/2'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib

namespace DirectedGlobalMincut.Sampling

theorem theorem_1_1_parameters (lam C : ℝ) (hlam : 0 < lam) (hC1 : lam ≤ C) (hC2 : C ≤ 5 / 4 * lam)
    (n : ℕ) :
    4 / 5 * C ≤ lam ∧ lam < 4 / 3 * (4 / 5 * C) ∧ 16 * n ≤ 2 ^ Nat.clog 2 (16 * n) ∧
      lam / (4 / 5 * C) + (2 : ℝ)⁻¹ ^ Nat.clog 2 (16 * n) * ((n : ℝ) - 1) < 3 / 2 := by sorry

end DirectedGlobalMincut.Sampling
