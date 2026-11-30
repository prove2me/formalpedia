-- Prove2me | Theorems.hex_e6.hex_99.Thm_FoundationsML_MultiClass_decoupled_power_models_and_truncated_model_defect
-- name    : FoundationsML.MultiClass.decoupled_power_models_and_truncated_model_defect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:21:09.346478+00:00
-- url     : https://prove2.me/theorems/e699a618-e913-48ca-a146-ee14179bcbfa
-- title:
--   Power decoupled models $q=(f^*)^{p-1}$; the printed truncated $t(u)=\frac1p\min(u_+^p,p(u-1)+1)$ is affine (Zhang §4.4.2)
-- statement:
--   This concerns the power-type decoupled probability models of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.2, page 1240). Each has $\psi(u)=-u$ and $s(u)=u$, so each optimal score $f^\ast_c$ minimizes the one-dimensional risk $x\mapsto-q_cx+t(x)$. Zhang lists three choices of $t$, all with $p>1$. The theorem confirms the first two and shows that the third, as printed, is defective; it also verifies the intended version.
--
--   **Statement.** Let $p>1$, $r\ge0$, and $x^\ast=r^{1/(p-1)}$.
--
--   1. ($t(u)=\frac1p|u|^p$.) $x^\ast$ minimizes $-rx+\frac1p|x|^p$ over $\mathbb R$, $x^\ast\ge0$, and $r=(x^\ast)^{p-1}$. This is Zhang's model $q_c=\mathrm{sign}(f^\ast_c)|f^\ast_c|^{p-1}$, and "at the solution $f^\ast_c\ge0$".
--   2. ($t(u)=\frac1p\max(u,0)^p$.) $x^\ast$ also minimizes $-rx+\frac1p\max(x,0)^p$. Moreover $x^\ast\le1$ if and only if $r\le1$; this is Zhang's remark that "at the optimal solution, we still require $f^\ast_c\le1$".
--   3. (The printed truncated model is degenerate.) For every $u\in\mathbb R$,
--   $$\frac1p\min\big(\max(u,0)^p,\ p(u-1)+1\big)=u-1+\frac1p .$$
--   So the printed $t$ is affine. For every $r<1$, the risk $-rx+t(x)$ is unbounded below, and $W(q,\cdot)$ has no minimizer whenever some $q_c<1$. The claimed model $q_c=\min(\max(f^\ast_c,0),1)^{p-1}$ therefore cannot arise from the printed formula.
--   4. (Intended truncated model.) Let $\tilde t(u)=\frac1p\max(u,0)^p$ for $u\le1$ and $\tilde t(u)=u-1+\frac1p$ for $u>1$: the power on $[0,1]$, extended linearly with matching slope. For $0\le r\le1$, the point $x^\ast\in[0,1]$ minimizes $-rx+\tilde t(x)$, giving $r=\min(\max(x^\ast,0),1)^{p-1}$ as Zhang intends.
--
--   Items 3–4 locate the defect. Bernoulli's inequality $u^p\ge1+p(u-1)$ shows that the minimum in the printed formula always selects the linear branch. The piecewise definition, power on $[0,1]$ and tangent line beyond $1$, yields the model Zhang describes.
--
--   **Formalization Note.** Real powers are `Real.rpow`. The intended model $\tilde t$ is written with an `if` on $x\le1$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.4.2, p. 1240: models phi(u)=-u with t(u)=|u|^p/p, t(u)=max(u,0)^p/p, and t(u)=(1/p)min(max(u,0)^p, p(u-1)+1) (printed formula degenerate; intended piecewise)

import Mathlib

namespace FoundationsML.MultiClass

open Real

theorem decoupled_power_models_and_truncated_model_defect (p : ℝ) (hp : 1 < p) :
    (∀ r : ℝ, 0 ≤ r →
      0 ≤ r ^ (1 / (p - 1)) ∧ r = (r ^ (1 / (p - 1))) ^ (p - 1) ∧
      (∀ x : ℝ, -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤ -r * x + |x| ^ p / p) ∧
      (∀ x : ℝ, -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤
        -r * x + (max x 0) ^ p / p) ∧
      (r ^ (1 / (p - 1)) ≤ 1 ↔ r ≤ 1)) ∧
    (∀ u : ℝ, min ((max u 0) ^ p) (p * (u - 1) + 1) / p = u - 1 + 1 / p) ∧
    (∀ r : ℝ, r < 1 → ∀ M : ℝ, ∃ x : ℝ, -r * x + min ((max x 0) ^ p) (p * (x - 1) + 1) / p < M) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ x : ℝ,
      -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤
        -r * x + (if x ≤ 1 then (max x 0) ^ p / p else x - 1 + 1 / p)) := by sorry

end FoundationsML.MultiClass
