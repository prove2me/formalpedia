-- Prove2me | Theorems.hex_fe.hex_74.Thm_DynPrincipalAgent_HJB_proposition_4_2_step1_estimate
-- name    : DynPrincipalAgent.HJB.proposition_4_2_step1_estimate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:14:52.17895+00:00
-- url     : https://prove2.me/theorems/fe74a204-aac8-5bcb-8edb-007a0aee9afd
-- title:
--   Prop 4.2 (ii) Step 1: $u(\theta;t_1,x_1)-u(\theta;t,x)\le C_0(t_1-t)$
-- statement:
--   Let $0\le t\le t_1\le T$, $x\in\mathbb R$, and let $g$ be the value of a new hire, with value function
--   $$
--   u_g(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big].
--   $$
--   Let $\eta^0$ be a deterministic, measurable payment on $[t,t_1)$ with $-K_0\le\eta^0\le C_0$, such that $f(\theta;\cdot,\eta^0)$ is integrable on $[t,t_1]$ and
--   $$
--   \underline L^\theta_s<x-\int_t^sf(\theta;r,\eta^0_r)\,dr\quad\text{for } s\in[t,t_1).
--   $$
--   Put $x_1=x-\int_t^{t_1}f(\theta;r,\eta^0_r)\,dr$. If the set of values at $(t,x)$ is bounded above and the set of values at $(t_1,x_1)$ is nonempty, then
--   $$
--   u_g(\theta;t_1,x_1)-u_g(\theta;t,x)\le C_0\,(t_1-t).
--   $$
--
--   This is the conclusion of Step 1 of the proof of Proposition 4.2 (ii) (pp. 23–24), $u_1(\theta;\delta,x_\delta)-u_1(\theta;0,x)\le C_0\delta$ (with $t=0$, $t_1=\delta$, $\eta^0$ from (4.19), and $g=\bar u_0$). Combined with (4.2) it gives one direction of the time-regularity estimate (4.3).
--
--   **Formalization Note.** `Model.uWith` is the supremum (`sSup`) of `Model.valSetWith`. Since `sSup` on $\mathbb R$ is a junk value for empty or unbounded sets, boundedness at $(t,x)$ and nonemptiness at $(t_1,x_1)$ are stated as hypotheses.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, proof of Proposition 4.2 (ii), Step 1, pp. 23–24 (u1(θ; δ, xδ) − u1(θ; 0, x) ≤ C0 δ).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_step1_estimate {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) (g : ℝ → ℝ) (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hpath : ∀ s : ℝ≥0, t ≤ s → s < t₁ →
      M.Lund θ s < x - ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal))
    (hbdd : BddAbove (M.valSetWith S g θ t x))
    (hne : (M.valSetWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal))).Nonempty) :
    M.uWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) - M.uWith S g θ t x
      ≤ M.C₀ * ((t₁ : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
