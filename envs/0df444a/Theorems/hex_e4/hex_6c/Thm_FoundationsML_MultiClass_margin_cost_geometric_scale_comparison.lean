-- Prove2me | Theorems.hex_e4.hex_6c.Thm_FoundationsML_MultiClass_margin_cost_geometric_scale_comparison
-- name    : FoundationsML.MultiClass.margin_cost_geometric_scale_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:53:31.933013+00:00
-- url     : https://prove2.me/theorems/e46c884d-158f-50a1-a4e6-8fb6e9313267
-- title:
--   Geometric discretization $\delta_k=c^{-k}$ of the margin scale: constant $4c$ for any $c>1$ (Koltchinskii–Panchenko, Remark after Theorem 2)
-- statement:
--   This makes precise the Remark after Theorem 2 of Koltchinskii and Panchenko: the constant $8$ in front of the Rademacher complexity in Theorem 2 can be replaced by $4c$ for any $c>1$, at the price of changing the logarithmic term to $\log\log_c(c/\delta)$.
--
--   Let $n\ge1$, $c>1$, $L,R\ge0$, and let $\varphi:\mathbb R\to\mathbb R$ be nonincreasing with $\varphi(x)=1$ for $x\le0$. Fix margins $f_1,\dots,f_n$ and a scale $\delta\in(0,1]$. Then there is an integer $k\ge1$ with $c^{-k}<\delta\le c^{-k+1}$ such that, with $\delta_k=c^{-k}$,
--
--   $$
--   \frac1n\sum_{i=1}^n\varphi\Big(\frac{f_i}{\delta_k}\Big)+4\,(c^kL)\,R+\sqrt{\frac{\log k}{n}}
--   \ \le\ \frac1n\sum_{i=1}^n\varphi\Big(\frac{f_i}{\delta}\Big)+\frac{4cL}{\delta}R+\sqrt{\frac{\log\log_c(c/\delta)}{n}} .
--   $$
--
--   The left-hand side is the $k$-th term of Theorem 1 for the cost functions $\varphi_k=\varphi(\cdot/c^{-k})$, whose Lipschitz constants are $c^kL(\varphi)$. Hence Theorem 1 yields the variant of Theorem 2 with constant $4c$ and logarithmic term $\log\log_c(c/\delta)$. The case $c=2$ is [margin_cost_dyadic_scale_comparison](FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison).
--
--   **Formalization Note** As in the proof of Theorem 1, $\varphi$ is normalized to equal $1$ on $(-\infty,0]$ (replace $\varphi$ by $\varphi\wedge1$).
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, Remark after Theorem 2, p. 8 (the constant 8 can be replaced by 4c for any c > 1, with minor changes in the logarithmic term)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem margin_cost_geometric_scale_comparison {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 1 < c) (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (φ : ℝ → ℝ) (hφ : Antitone φ) (hφ1 : ∀ x ≤ 0, φ x = 1) (f : Fin n → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ c⁻¹ ^ k < δ ∧ δ ≤ c * c⁻¹ ^ k ∧
      (1 / n : ℝ) * ∑ i, φ (f i / c⁻¹ ^ k) + 4 * (L * c ^ k) * R +
          Real.sqrt (Real.log k / n) ≤
        (1 / n : ℝ) * ∑ i, φ (f i / δ) + 4 * c * L / δ * R +
          Real.sqrt (Real.log (Real.logb c (c / δ)) / n) := by sorry

end FoundationsML.MultiClass
