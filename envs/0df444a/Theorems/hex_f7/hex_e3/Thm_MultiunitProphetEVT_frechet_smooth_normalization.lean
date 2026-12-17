-- Prove2me | Theorems.hex_f7.hex_e3.Thm_MultiunitProphetEVT_frechet_smooth_normalization
-- name    : MultiunitProphetEVT.frechet_smooth_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:42:40.971809+00:00
-- url     : https://prove2.me/theorems/f7e35581-abad-5f0d-b67d-57ce39560ae9
-- title:
--   Fréchet domain: a smooth normalization $\tilde U(n)\sim U(n)$ with $n(1-\tilde U(n-1)/\tilde U(n))\to\gamma$
-- statement:
--   Let $F$ satisfy the extreme value condition with index $\gamma\in(0,1)$, and let $U(t)=F^{\leftarrow}(1-1/t)$ be its tail quantile function. Then there is a positive sequence $(\tilde U(n))_{n\ge 0}$ with
--
--   $$\frac{\tilde U(n)}{U(n)}\longrightarrow 1\qquad\text{and}\qquad n\left(1-\frac{\tilde U(n-1)}{\tilde U(n)}\right)\longrightarrow\gamma\qquad(n\to\infty).$$
--
--   This is the discrete form of equation (16) of the paper:
--
--   $$\frac{\tilde U(n-1)}{\tilde U(n)}=1-\frac{\gamma}{n}+o\!\left(\frac1n\right).$$
--
--   The paper obtains it from the Smooth Variation Theorem applied to $U\in RV_\gamma$. It is the normalization used to turn the CE recursion of Lemma 6.6 into the linear asymptotic recursion (21) to which Lemma C.3 applies. Only the sequence $n\mapsto\tilde U(n)$ is needed there, so it is stated for sequences.
--
--   **Formalization Note.** $U$ is `U μ`, evaluated at the natural numbers $n$. The sequence $\tilde U$ is existentially quantified; at $n=0$ the expression $\tilde U(n-1)$ uses natural-number subtraction, which does not affect the limit.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.7, p. 14 (PDF 14), eq. (16): 'By the Smooth Variation Theorem [12, Theorem 1.8.2], there exists an eventually continuously differentiable function Ũ ∼ U such that nŨ′(n)/Ũ(n) → γ. Consequently, Ũ(n−1)/Ũ(n) = 1 − γ/n + o(1/n)'; [12] = N. H. Bingham, C. M. Goldie and J. L. Teugels, Regular Variation, Cambridge University Press, 1987, Theorem 1.8.2, p. 45.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem frechet_smooth_normalization (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ V : ℕ → ℝ, (∀ n : ℕ, 0 < V n) ∧
      Tendsto (fun n : ℕ => V n / U μ n) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - V (n - 1) / V n)) atTop (nhds γ) := by sorry

end MultiunitProphetEVT
