-- Prove2me | Theorems.hex_e2.hex_67.Thm_FoundationsML_MultiClass_coupled_truncated_pnorm_probability_model
-- name    : FoundationsML.MultiClass.coupled_truncated_pnorm_probability_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:55.95127+00:00
-- url     : https://prove2.me/theorems/e2673736-8897-517e-8dda-0312be05c049
-- title:
--   Truncated coupled $p$-norm model: $q_c=S^{(p-p')/p'}\max(f_c,0)^{p'-1}$ (Zhang, Section 4.4.3)
-- statement:
--   This verifies the truncated variant of the second coupled formulation in Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.3, p. 1241). It also fixes the exponent in the printed truncation.
--
--   **Setting.** In the unconstrained background discriminative method, Eq. (16), take $\psi(u)=-u$, $s(u)=\frac1p|u|^{p/p'}$ and the truncated power
--   $$
--   t(u)=\max(u,0)^{p'},\qquad p,p'>1 .
--   $$
--   For class probabilities $q\in\Lambda_K$ ($q_c\ge0$, $\sum_cq_c=1$), the conditional risk is
--   $$
--   W(q,f)=-\sum_cq_cf_c+\frac1p\Big(\sum_k\max(f_k,0)^{p'}\Big)^{p/p'} .
--   $$
--
--   **Statement.** Let $f$ minimize $W(q,\cdot)$ over $\mathbb R^K$ and $S=\sum_k\max(f_k,0)^{p'}$. Then:
--
--   1. $S>0$;
--   2. for every class $c$,
--   $$
--   q_c=\Big(\sum_{k=1}^K\max(f_k,0)^{p'}\Big)^{(p-p')/p'}\max(f_c,0)^{p'-1}.
--   $$
--
--   This is Zhang's displayed probability model for the truncated variant. Classes with non-positive optimal score receive probability $0$, so zero conditional probabilities are modelled with finite scores.
--
--   **Remark on the source.** The paper writes the replacement as "$t(u)=\max(0,u)^p$". With exponent $p$, the first-order condition would read $q_c=\frac p{p'}\big(\sum_k\max(f_k,0)^p\big)^{(p-p')/p'}\max(f_c,0)^{p-1}$, not the displayed model. The displayed model corresponds to $t(u)=\max(0,u)^{p'}$, which is the version proved here.
--
--   **Formalization Note.** Real powers are `Real.rpow`; $0^{a}=0$ for $a>0$, so the formula covers $f_c\le0$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1241, Section 4.4.3 (truncated variant t(u)=max(0,u)^{p'}; printed exponent p corrected)

import Mathlib

namespace FoundationsML.MultiClass

open Finset Real

theorem coupled_truncated_pnorm_probability_model {K : ℕ} (p p' : ℝ) (hp : 1 < p) (hp' : 1 < p') (q : Fin K → ℝ)
    (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, -∑ c, q c * f c + (1 / p) * (∑ k, (max (f k) 0) ^ p') ^ (p / p') ≤
      -∑ c, q c * g c + (1 / p) * (∑ k, (max (g k) 0) ^ p') ^ (p / p')) :
    0 < ∑ k, (max (f k) 0) ^ p' ∧
    ∀ c, q c = (∑ k, (max (f k) 0) ^ p') ^ ((p - p') / p') * (max (f c) 0) ^ (p' - 1) := by sorry

end FoundationsML.MultiClass
