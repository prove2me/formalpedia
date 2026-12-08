-- Prove2me | Theorems.hex_ea.hex_0d.Thm_DynPrincipalAgent_HJB_ito_stopped_general
-- name    : DynPrincipalAgent.HJB.ito_stopped_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:24:09.300487+00:00
-- url     : https://prove2.me/theorems/ea0d9f36-16af-57ff-a28e-853f21031c52
-- title:
--   Stopped Itô integrals: $\int_t^T G\mathbf 1_{(t,\tau]}dB=I_\tau-I_t$
-- statement:
--   Let $B$ be the Brownian motion of the setting, $\mathbb F^t$ the filtration of the shifted Brownian motion $B^t$, and $t<T$. Let $I=\int_0^\cdot G\,dB$ be the Itô integral of $G$ on $[0,T]$ for $\mathbb F^t$, with almost surely continuous paths on $[t,T]$. Let $\tau$ be an $\mathbb F^t$-stopping time ($\{\tau\le s\}\in\mathcal F^t_s$ for all $s$) with $t\le\tau\le T$. If $J$ is the Itô integral of the stopped integrand $G\,\mathbf 1_{(t,\tau]}$, then
--   $$
--   J_T=I_\tau-I_t\qquad\text{almost surely, i.e.}\qquad \int_t^{T}G_s\mathbf 1_{\{s\le\tau\}}\,dB_s=\int_t^\tau G_s\,dB_s .
--   $$
--
--   This is the basic identity for stochastic integrals up to a stopping time. Every random-time concatenation of contracts in the paper relies on it: the contract (4.13) of Lemma 4.7, which pays $(C_0,1)$ until $\tau^\delta$ and then switches to the contract (3.6); the contract (4.15) in the proof of Proposition 4.2 (i); and the quitting sequences of Section 5. In each case $\int Z\,dB$ for a $Z$ cut at a quitting time is identified with the stopped integral.
--
--   **Formalization Note.** The Itô integral is the $L^2$ construction `Peng1990.SMP.IsItoIntegral`. The stopping-time property is stated directly as measurability of $\{\tau\le s\}$, with $\tau$ valued in $\mathbb R_{\ge0}$.
-- source:
--   Standard (e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Proposition 3.2.10 / Problem 3.2.27); used for the stopped contracts in J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (4.13), proof of Proposition 4.2 (4.15), Section 5 (5.8).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_stopped_general {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    J T =ᵐ[S.P] fun ω => I (τ ω) ω - I t ω := by sorry
end DynPrincipalAgent.HJB
