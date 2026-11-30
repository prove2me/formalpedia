-- Prove2me | Theorems.hex_ff.hex_c2.Thm_FoundationsML_MultiClass_levy_rate_lower_bound_asymptotic_step
-- name    : FoundationsML.MultiClass.levy_rate_lower_bound_asymptotic_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:46:06.219872+00:00
-- url     : https://prove2.me/theorems/ffc291e6-23ef-5e90-9fdd-0de1a3c6dd22
-- title:
--   $c\,n^{-1/2}e^{-4n\delta^2}\le e^{-\delta^{-\alpha}/2}\Rightarrow\delta\ge c'n^{-1/(2+\alpha)}$ for large $n$ (Koltchinskii–Panchenko, proof of Proposition 2)
-- statement:
--   This theorem is the final asymptotic step in Koltchinskii and Panchenko's Proposition 2. That proposition shows that the rate $n^{-1/(2+\alpha)}$ obtained in Theorem 9 for $\sup_{f}L(F_{n,f},F_f)$ (Lévy distance between empirical and true margin distributions) cannot be improved.
--
--   Let $\alpha>0$ and $c>0$. There exist a constant $c'>0$ and an integer $N$ such that for all $n\ge N$ and all $\delta>0$,
--   $$
--   c\,n^{-1/2}\exp\{-4n\delta^2\}\le\exp\Big\{-\frac{\delta^{-\alpha}}2\Big\}\quad\Longrightarrow\quad\delta\ge c'\,n^{-1/(2+\alpha)} .
--   $$
--
--   In the paper, the left inequality follows from the binomial lower bound (2.11) applied to the event (4.8). It is written there with exponent $\delta^{-2/(1+2\beta)}$, where $\beta=\frac1\alpha-\frac12$, so that $\frac2{1+2\beta}=\alpha$. Any sequence $\delta_n$ with $\sup_fL(F_{n,f},F_f)=O_P(\delta_n)$ must satisfy it. The present theorem then yields $\delta_n\ge c'n^{-1/(2+\alpha)}$, which is the paper's conclusion $\delta\ge cn^{-\frac{1+2\beta}{4(1+\beta)}}=cn^{-\frac1{2+\alpha}}$.
--
--   **Formalization Note** Powers are real powers. The constants are explicit in the proof: $c'=\min\{1/4,\,4^{-1/\alpha}\}$, and $N$ depends on $\alpha$ and $c$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, proof of Proposition 2, pp. 21-22: exp(-2^{-1} delta^{-2/(1+2beta)}) >= c n^{-1/2} exp(-4 n delta^2) ... 'This finally implies that delta >= c n^{-(1+2beta)/(4(1+beta))} = c n^{-1/(2+alpha)}', beta = 1/alpha - 1/2

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem levy_rate_lower_bound_asymptotic_step (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ δ : ℝ, 0 < δ →
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * n * δ ^ 2)) ≤ Real.exp (-(δ ^ (-α) / 2)) →
      c' * (n : ℝ) ^ (-(1 / (2 + α))) ≤ δ := by sorry

end FoundationsML.MultiClass
