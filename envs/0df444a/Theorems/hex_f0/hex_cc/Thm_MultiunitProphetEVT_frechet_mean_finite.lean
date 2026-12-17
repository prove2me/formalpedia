-- Prove2me | Theorems.hex_f0.hex_cc.Thm_MultiunitProphetEVT_frechet_mean_finite
-- name    : MultiunitProphetEVT.frechet_mean_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:42:31.107551+00:00
-- url     : https://prove2.me/theorems/f0ccf5d0-cb71-5b56-87cd-a24c2adb8fde
-- title:
--   Fréchet domain with $\gamma<1$: finite mean
-- statement:
--   Let $X\ge 0$ have distribution $F$ over $\mathbb R_+$, and suppose $F$ satisfies the extreme value condition with index $\gamma\in(0,1)$. Then $X$ has a finite mean:
--
--   $$\mathbb E[X]=\int_0^\infty \bar F(u)\,du<\infty .$$
--
--   The proof of Proposition 6.7 uses this fact implicitly: the CE recursion of Lemma 6.6 requires $\mathbb E[X]<\infty$, and the integral $\int_0^\infty\bar F$ is finite because $\bar F\in RV_{-1/\gamma}$ with $-1/\gamma<-1$. The paper describes the regime $\gamma\in(0,1)$ as heavy-tailed of regularly varying type *with finite mean*; this theorem makes that precise.
--
--   **Formalization Note.** "Over $\mathbb R_+$" is `μ (Iio 0) = 0`. A finite mean is `Integrable (fun x => x) μ`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Section 6.2, proof of Proposition 6.7, pp. 14–15 (PDF 14–15): Lemma 6.6 is applied for F over ℝ₊ with γ ∈ (0,1), which requires E[X] < ∞; cf. p. 6 (PDF 6): γ ∈ (0,1) is 'the case corresponding to F being a heavy-tailed distribution of the regularly varying type with finite mean'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem frechet_mean_finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Integrable (fun x : ℝ => x) μ := by sorry

end MultiunitProphetEVT
