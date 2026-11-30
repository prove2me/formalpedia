-- Prove2me | Theorems.hex_e7.hex_f5.Thm_GevreyGibbsSep_gevrey_step
-- name    : GevreyGibbsSep.gevrey_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:36.383273+00:00
-- url     : https://prove2.me/theorems/e7f5dcda-4594-59fe-bc69-c5499bd7f95e
-- title:
--   A Gevrey-$(1+1/m)$ smooth step function
-- statement:
--   Let $m\ge 1$ be an integer. There is a function $\theta:\mathbb R\to[0,1]$ of class $C^\infty$ with
--   $$\theta(x)=0\ \ (x\le 0),\qquad \theta(x)=1\ \ (x\ge 1),$$
--   and constants $A\ge 1$, $B>0$ (depending only on $m$) such that for every $n\ge 1$ and every $x\in\mathbb R$
--   $$\big|\theta^{(n)}(x)\big|\le A\,B^n\,(n!)^{1+1/m}.$$
--
--   That is, $\theta$ is a smooth step of Gevrey class $s=1+\tfrac1m$; since $(n!)^{1+1/m}\le (n!)^s$ whenever $s\ge 1+\tfrac1m$, it is $s$-Gevrey for every $s>1$ once $m\ge 1/(s-1)$. This is the one-dimensional building block of the hard instances of Section IV.B (the mollified step $\theta_1$ of Definition B.5, built from a mollifier with the Gevrey bounds of Proposition B.1): products of rescaled copies of $\theta$ give smooth indicators of cells whose derivatives of every order are controlled.
--
--   **Formalization Note** Derivatives are `iteratedDeriv`; the bound is stated with the real power $(n!)^{1+1/m}$.
-- source:
--   Olivucci et al., arXiv:2608.24527 (STOC 2027 #68), Appendix B.3.a: Definition B.5 (mollified step θ_1, Eq. (B16)) and Proposition B.1 (s-Gevrey property of ψ_s, Eqs. (B18)-(B19)), pp.37-38; here with the mollifier exp(-x^{-m}-(1-x)^{-m})

import Mathlib

namespace GevreyGibbsSep

theorem gevrey_step : ∀ m : ℕ, 1 ≤ m → ∃ θ : ℝ → ℝ, ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ ∧ (∀ x : ℝ, x ≤ 0 → θ x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → θ x = 1) ∧ (∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv n θ x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) := by sorry

end GevreyGibbsSep
