-- Prove2me | Theorems.hex_e1.hex_03.Thm_MultiunitProphetEVT_gumbel_U_ratio
-- name    : MultiunitProphetEVT.gumbel_U_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:06:22.35745+00:00
-- url     : https://prove2.me/theorems/e103f5e5-b5ba-5fa1-ae09-f87b2af076bf
-- title:
--   Gumbel domain: $U(ct)/U(t)\to1$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with $\gamma=0$ (Gumbel domain), and let $U(t)=F^{\leftarrow}(1-1/t)$. Then for every fixed $c>0$,
--
--   $$\lim_{t\to\infty}\frac{U(ct)}{U(t)}=1 .$$
--
--   This is the consequence of the Gumbel quantile relation $U(ct)=U(t)+a(t)\log c+o(a(t))$, with $a(t)=o(U(t))$ (Remark C.4), that the paper uses in the proof of Proposition 6.9 (and, through it, Proposition 6.5). It holds whether the right end-point $x^*$ is finite or infinite. It is what turns lower bounds of the form $V(n,k)\ge k\,U(cn)(1-\varepsilon)$ into $\liminf V(n,k)/U(n)\ge k$.
--
--   **Formalization Note.** The limit is along real $t\to\infty$; $U$ is `U μ`, and "over $\mathbb R_+$" is `μ (Iio 0) = 0`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.9, p. A20 (PDF 39): 'For F ∈ D_0, the Gumbel quantile relation gives, for every fixed c > 0, U(cn) = U(n) + a(n) log c + o(a(n)), where a(n) = o(U(n)). Hence U(cn)/U(n) → 1.'

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem gumbel_U_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => U μ (c * t) / U μ t) atTop (nhds 1) := by sorry

end MultiunitProphetEVT
