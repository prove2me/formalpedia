-- Prove2me | Theorems.hex_dc.hex_f1.Thm_DynPrincipalAgent_HJB_lemma_4_7_value_function_lower_bound
-- name    : DynPrincipalAgent.HJB.lemma_4_7_value_function_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:47:01.582872+00:00
-- url     : https://prove2.me/theorems/dcf1f21d-cffc-5225-8e6e-06280da33a70
-- title:
--   Lemma 4.7: $\underline u_0(t)\le u_1(\theta;t,x)+C\rho_0(\delta)$ near the lower barrier
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. Let $\delta\in(0,1]$ and $t\ge0$ satisfy $t+2\delta\le T$ and $(1+\Lambda_1+3\Lambda_0)\delta<1/\Lambda_0$. Let the initial state $x$ satisfy
--
--   $$
--   \underline L^\theta_t\le x\le\underline L^\theta_t+\delta,\qquad x\le\overline L^\theta_t .
--   $$
--
--   Let $g$ be a measurable function with $|g|\le K$ on $[0,T]$ and $|g(s)-g(s')|\le\rho_0(|s-s'|)$ on $[0,T]$, where $\rho_0$ is nondecreasing on $[0,\infty)$. Let $u_g(\theta;t,x)$ be the value of the problem (3.9) at $(t,x)$ with new-hire value $g$, i.e. the supremum of $J_1(\theta;t,x,\eta,Z)$ over admissible contracts; for $g=\underline u_0$ this is $u_1(\theta;t,x)$. Assume this supremum is finite (the value set is bounded above). Assume also that a version $I$ of $\int I^h(\theta;s,1)\mathbf 1_{[t,T]}(s)\,dB_s$ with almost surely continuous paths on $[t,T]$ is given, and that $s\mapsto I^h(\theta;s,0)$ is measurable. Then
--
--   $$
--   g(t)-u_g(\theta;t,x)\le\rho_0(\delta)+(\Lambda_0+C_0)\delta+\big(2K+(\Lambda_0+2C_0)T\big)\Big(c_1\sqrt\delta+\frac{e^{\Lambda_0^2T/2}\sqrt{2\delta}}{1/\Lambda_0-(1+\Lambda_1+3\Lambda_0)\delta}\Big),
--   $$
--
--   where $c_1=2\big((1+\Lambda_1+2\Lambda_0)+\Lambda_0\big)+2e^{2\Lambda_0^2}$.
--
--   With $g=\underline u_0$ this is the inequality $\underline u_0(t)\le u_1(\theta;t,x)+C\rho_0(\delta)$ for $x\in(\underline L^\theta_t,\underline L^\theta_t+\delta]$, which the proof of Proposition 4.4 derives from (4.14) to obtain the boundary condition $u_1(\theta;t,\underline L^\theta_t+)\ge\underline u_0(t)$.
--
--   **Formalization Note.** $u_g$ is the platform's `uWith`, the real supremum `sSup` of `valSetWith`; the boundedness hypothesis makes this supremum meaningful. The measurability of $s\mapsto I^h(\theta;s,0)$ is needed only because $I^h(\theta;s,\cdot)$ is otherwise unconstrained for $s>T$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, Lemma 4.7, (4.14), p. 18, as used in the proof of Proposition 4.4, p. 24 ('by (4.14) we have u_0(t) <= u_1(theta;t,x) + C rho_0(delta) for all x in (L_t, L_t + delta]'); u_1 of (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_value_function_lower_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (hIh0 : Measurable fun s : ℝ => M.Ih θ s 0)
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ) (hgm : Measurable g)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0))
    (hbdd : BddAbove (M.valSetWith S g θ t x)) :
    g t - M.uWith S g θ t x ≤ ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
      (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
        ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ +
          Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ)) := by sorry
end DynPrincipalAgent.HJB
