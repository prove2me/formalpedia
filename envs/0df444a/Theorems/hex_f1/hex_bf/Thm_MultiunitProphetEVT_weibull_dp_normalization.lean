-- Prove2me | Theorems.hex_f1.hex_bf.Thm_MultiunitProphetEVT_weibull_dp_normalization
-- name    : MultiunitProphetEVT.weibull_dp_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:48:24.353118+00:00
-- url     : https://prove2.me/theorems/f1bf89a7-8bb0-5ba7-a9ef-765bb0ef6a50
-- title:
--   Weibull domain: smooth normalization $A(n)\sim x^*-U(n)$ for the DP deficiency recursion
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with index $\gamma<0$, with finite right end-point $x^*$. Write $U(n)=F^{\leftarrow}(1-1/n)$ and $\tilde R(s)=\int_{x^*-s}^{\infty}\bar F(u)\,du$. Then there is a positive sequence $(A(n))$ such that
--
--   1. $A(n)/(x^*-U(n))\to1$;
--   2. $n\big(1-A(n-1)/A(n)\big)\to\gamma$;
--   3. for every $y>0$,
--   $$\lim_{n\to\infty}\frac{n\,\tilde R\big(A(n-1)\,y\big)}{A(n)}=\frac{-\gamma}{1-\gamma}\,y^{-(1-\gamma)/\gamma}.$$
--
--   Item 2 is the smooth-variation property (69) of the paper ($\tilde a(n-1)/\tilde a(n)=1-\gamma/n+o(1/n)$, from the Smooth Variation Theorem of Bingham–Goldie–Teugels), and item 3 is the normalized tail limit (65) with $a$ replaced by the smooth version. Together they turn the deficiency recursion $D_j(n)=D_j(n-1)-\tilde R(D_j(n-1)-D_{j-1}(n-1))$ (Lemma 6.2 rewritten at the end-point) into the normalized form used in Propositions 6.4 and 6.8.
--
--   **Formalization Note.** The sequence is built explicitly as a solution of $n\tilde R(A)=\frac{-\gamma}{1-\gamma}A$; only items 1–3 are asserted.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Appendix C.3, proof of Proposition 6.4 (PDF pp. 35–36), eq. (65) and the recursion for D_j(n); Appendix C.7, proof of Proposition 6.8 (PDF p. 38), eq. (69) (Smooth Variation Theorem [12, Theorem 1.8.2]).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem weibull_dp_normalization (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ)
    (hxs : IsRightEndpoint μ xs) :
    ∃ A : ℕ → ℝ, (∀ n : ℕ, 0 < A n) ∧
      Tendsto (fun n : ℕ => A n / (xs - U μ n)) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - A (n - 1) / A n)) atTop (nhds γ) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) *
        (∫ u in Ioi (xs - A (n - 1) * y), tailF μ u) / A n) atTop
        (nhds (-γ / (1 - γ) * y ^ (-(1 - γ) / γ))) := by sorry

end MultiunitProphetEVT
