-- Prove2me | Theorems.hex_e1.hex_18.Thm_DynPrincipalAgent_HJB_lemma_4_7_value_gap
-- name    : DynPrincipalAgent.HJB.lemma_4_7_value_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:14:51.103534+00:00
-- url     : https://prove2.me/theorems/e1184bc9-e62e-50b1-891b-bd22f396bb4e
-- title:
--   Lemma 4.7 for the contract $(C_0,1)$: $\mathbb E^{\theta,1}[(g(t)-P)^+]\le\rho_0(\delta)+C\sqrt\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, times $t\ge0$ and $0<\delta\le1$ with $t+2\delta\le T$, and set $T_\delta=T-\delta$. Let $x\le\underline L^\theta_t+\delta$. Let $\tau$ be the quitting time of the contract $(\eta,Z)=(C_0,1)$ started at $(t,x)$, that is, the first time the utility
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,C_0)+H(\theta;r,1)\big]dr+B_s-B_t
--   $$
--   hits $\underline L^\theta_s$ (and $T$ if it does not). Let $\mathbb P^{\theta,1}$ be the Girsanov measure of the effort $I^h(\theta;\cdot,1)$.
--
--   Let $g$ be bounded by $K$ on $[0,T]$ with a nondecreasing modulus of continuity $\rho_0$; it plays the role of the outside option $\underline u_0$. Let $\bar\eta\le C_0$ on $[T_\delta,T]$ be any continuation payment. With the payoff
--   $$
--   P=\mathbf 1_{\{\tau\le T_\delta\}}\Big[g(\tau)+\int_t^\tau\big(I^h(\theta;s,1)-C_0\big)ds\Big]+\mathbf 1_{\{\tau>T_\delta\}}\Big[\int_t^{T_\delta}\big(I^h(\theta;s,1)-C_0\big)ds-\int_{T_\delta}^T\bar\eta_s\,ds\Big],
--   $$
--   we have
--   $$
--   \mathbb E^{\theta,1}\big[(g(t)-P)^+\big]\le\rho_0(\delta)+(\Lambda_0+C_0)\,\delta+\big(2K+(\Lambda_0+2C_0)T\big)\,C_q\sqrt\delta,
--   $$
--   where $C_q=2\big(1+\Lambda_1+3\Lambda_0\big)+2e^{2\Lambda_0^2}$.
--
--   This is the conclusion $\underline u_0(t)-J_1(\theta;t,x,\eta,Z)\le C\rho_0(\delta)+C\sqrt\delta\le C\rho_0(\delta)$ of Lemma 4.7 for the contract used in its proof. That contract is $(C_0,1)$ up to $\tau\wedge T_\delta$, followed by the contract of Lemma 3.4. It combines the case split `lemma_4_7_payoff_gap` with the quitting-probability bound `lemma_4_7_quit_prob`.
--
--   **Formalization Note** The payoff is written pathwise and the bound is on its positive part, as a lower integral of `ENNReal.ofReal`. The identification of $\mathbb E^{\theta,1}[P]$ with $J_1$ of the concatenated contract is not part of this statement. The utility uses the Brownian motion $B$ itself as the stochastic integral $\int Z\,dB$ for $Z\equiv1$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (p. 21) and its proof (pp. 42-43): "u0(t) − J1(θ;t,x,η,Z) ≤ ρ0(δ) + δ + C P^{θ,1}(τ > t+δ) ... ≤ Cρ0(δ) + P^{θ,1}(inf_{t≤s≤t+δ}[B^{θ,1}_s − B^{θ,1}_t] > −Cδ) ≤ Cρ0(δ) + C√δ ≤ Cρ0(δ)".

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_value_gap {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (x : ℝ) (hx : x ≤ M.Lund θ t + δ)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t -
        (if (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω : ℝ) ≤ (M.T : ℝ) - δ then
          g (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω) +
            ∫ r in Icc (t : ℝ) (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω),
              (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc (t : ℝ) ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r))
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I)
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
          (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
          ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
            Real.sqrt δ)) := by sorry
end DynPrincipalAgent.HJB
