-- Prove2me | Theorems.hex_e9.hex_6a.Thm_FoundationsML_MultiClass_squared_losses_optimal_binary_risk_and_constant
-- name    : FoundationsML.MultiClass.squared_losses_optimal_binary_risk_and_constant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:45:06.520423+00:00
-- url     : https://prove2.me/theorems/e96aa745-1a93-5ab9-9751-e1b7df76756b
-- title:
--   $V_\varphi(q)=4q(1-q)$ for $(1-v)^2$ and $(1-v)_+^2$, and $c_\varphi=1/\sqrt2$ (Zhang, Remark 12)
-- statement:
--   This is Remark 12 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3). It computes the optimal binary conditional risk of two squared losses and the constant $c_\varphi$ in his quantitative one-versus-all bound (Theorem 11).
--
--   **Setting.** For a binary margin loss $\varphi$ and $q\in[0,1]$, Zhang defines
--   $$
--   V_\varphi(q)=\inf_{f\in\mathbb R}\big[q\,\varphi(f)+(1-q)\,\varphi(-f)\big].
--   $$
--   Theorem 11 requires a constant $c_\varphi>0$ with
--   $$
--   (q-q')^2\le c_\varphi^2\Big(2V_\varphi\big(\tfrac{q+q'}2\big)-V_\varphi(q)-V_\varphi(q')\Big),
--   $$
--   and concludes that the excess classification error of one-versus-all is at most $c_\varphi$ times the square root of the excess surrogate risk.
--
--   **Statement.** Let $q\in[0,1]$.
--
--   1. For the least-squares loss $\varphi(v)=(1-v)^2$, the infimum is attained at $f=2q-1$ and $V_\varphi(q)=4q(1-q)$.
--   2. For the squared hinge loss $\varphi(v)=(1-v)_+^2$, the infimum is attained at $f=2q-1$ and $V_\varphi(q)=4q(1-q)$.
--   3. For $V(r)=4r(1-r)$ and all real $r,r'$,
--   $$(r-r')^2\le\Big(\tfrac1{\sqrt2}\Big)^2\Big(2V\big(\tfrac{r+r'}2\big)-V(r)-V(r')\Big).$$
--
--   So both losses satisfy the hypothesis of Theorem 11 with $c_\varphi=1/\sqrt2$. For one-versus-all least squares, the excess classification error is at most $\big(\tfrac12\,\text{excess surrogate risk}\big)^{1/2}$.
--
--   **Formalization Note.** Each infimum is stated with `IsLeast` on the range of the conditional risk, which records both the lower bound and its attainment.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.3, Theorem 11 (definition of V_phi and c_phi condition) and Remark 12

import Mathlib

namespace FoundationsML.MultiClass

theorem squared_losses_optimal_binary_risk_and_constant (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsLeast (Set.range fun f : ℝ => q * (1 - f) ^ 2 + (1 - q) * (1 + f) ^ 2) (4 * q * (1 - q)) ∧
    IsLeast (Set.range fun f : ℝ => q * (max (1 - f) 0) ^ 2 + (1 - q) * (max (1 + f) 0) ^ 2)
      (4 * q * (1 - q)) ∧
    (∀ r r' : ℝ, (r - r') ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 *
      (2 * (4 * ((r + r') / 2) * (1 - (r + r') / 2)) - 4 * r * (1 - r) - 4 * r' * (1 - r'))) := by sorry

end FoundationsML.MultiClass
