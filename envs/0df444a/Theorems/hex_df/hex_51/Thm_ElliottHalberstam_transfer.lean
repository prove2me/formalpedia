-- Prove2me | Theorems.hex_df.hex_51.Thm_ElliottHalberstam_transfer
-- name    : ElliottHalberstam.transfer
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:51:48.670335+00:00
-- url     : https://prove2.me/theorems/df51f276-5fa4-5c14-9982-681a49058daf
-- title:
--   Abstract partial summation: transferring an Elliott–Halberstam bound
-- statement:
--   Let $E_1, E_2 : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ with $E_1 \ge 0$, and $0 < \theta < \theta' \le 1$. Suppose that
--   * $E_2(N;q) \le \alpha(N)E_1(N;q) + \sum_{2\le n<N}w(n)E_1(n;q)$ for $N \ge 2$, $q \ge 1$, with $\alpha, w \ge 0$ and $\alpha(N) + \sum_{2 \le n < N}w(n) \le 2(2 + \log N)$;
--   * the trivial bound $\sum_{q\le Q}E_1(n;q) \le 5(2+\log N)^3(n+Q)$ holds for $2 \le n \le N$, $Q \le N+1$;
--   * $E_1$ satisfies the level-$\theta'$ bound: for every $A>0$, $\sum_{q\le n^{\theta'}}E_1(n;q) \le C_A\, n/(\log n)^A$ for $n > 2$.
--
--   Then for every $A > 0$ there is $C > 0$ with
--   $$\sum_{q=1}^{Q}E_2(N;q) \le \frac{CN}{(\log N)^A}\qquad\text{for all } N \ge 2,\ Q \le (N+1)^\theta .$$
--
--   _Role:_ the common argument behind both directions of the $\pi$–$\vartheta$ equivalence.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L218-L349

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.transfer {E₁ E₂ : ℕ → ℕ → ℝ} {α w : ℕ → ℝ} {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ')
    (hθ'1 : θ' ≤ 1) (h1nn : ∀ n q, 0 ≤ E₁ n q)
    (hα : ∀ N, 2 ≤ N → 0 ≤ α N) (hw : ∀ n, 2 ≤ n → 0 ≤ w n)
    (htot : ∀ N, 2 ≤ N → α N + ∑ n ∈ Ico 2 N, w n ≤ 2 * (2 + Real.log N))
    (hAbel : ∀ N q, 2 ≤ N → 1 ≤ q → E₂ N q ≤ α N * E₁ N q + ∑ n ∈ Ico 2 N, w n * E₁ n q)
    (htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, E₁ n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q))
    (hsrc : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ n : ℕ, 2 < n →
      ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E₁ n q ≤ C * n / Real.log n ^ A)
    {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ N Q : ℕ, 2 ≤ N → (Q : ℝ) ≤ ((N : ℝ) + 1) ^ θ →
      ∑ q ∈ Icc 1 Q, E₂ N q ≤ C * N / Real.log N ^ A := by sorry
