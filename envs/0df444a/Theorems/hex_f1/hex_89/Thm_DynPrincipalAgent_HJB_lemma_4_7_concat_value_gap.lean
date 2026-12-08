-- Prove2me | Theorems.hex_f1.hex_89.Thm_DynPrincipalAgent_HJB_lemma_4_7_concat_value_gap
-- name    : DynPrincipalAgent.HJB.lemma_4_7_concat_value_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:19:08.19349+00:00
-- url     : https://prove2.me/theorems/f189db0c-35aa-5286-bba2-a042a2641005
-- title:
--   Lemma 4.7, (4.14): shortfall of the corrected concatenated contract (4.13)
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, and fix a type $\theta$. Let $\delta\in(0,1]$ and $t\ge0$ satisfy $t+2\delta\le T$ and $(1+\Lambda_1+3\Lambda_0)\delta<1/\Lambda_0$. Let the initial state $x$ satisfy
--
--   $$
--   \underline L^\theta_t\le x\le \underline L^\theta_t+\delta,\qquad x\le \overline L^\theta_t .
--   $$
--
--   Let $g$ be a function with $|g|\le K$ on $[0,T]$ and $|g(s)-g(s')|\le\rho_0(|s-s'|)$ on $[0,T]$, where $\rho_0$ is nondecreasing on $[0,\infty)$; in the paper $g=\underline u_0$. Let $I$ be a version of the Itô integral $\int I^h(\theta;s,1)\mathbf 1_{[t,T]}(s)\,dB_s$, in the filtration $\mathbb F^t$, with almost surely continuous paths on $[t,T]$. Write $\mathbb P^{\theta,1}$ for the Girsanov measure of the constant contract $(C_0,1)$ started at $t$.
--
--   Then there are an $\mathbb F^t$-optional time $\tau\in[t,T-\delta]$, a random state $\xi$ and an integer $N$ such that, for every $n\ge N$, the contract
--
--   $$
--   (\tilde\eta_s,\tilde Z_s)=\mathbf 1_{\{s\le\tau\}}(C_0,1)+\mathbf 1_{\{s>\tau\}}\big(\eta^{n}_s(\theta;\tau,\xi),\,0\big)
--   $$
--
--   has the following two properties.
--
--   1. It belongs to $\mathcal A^\theta_{t,x}$. This is the corrected version of (4.13): it follows $(C_0,1)$ until the state reaches $\underline L^\theta$ or $\overline L^\theta$, or until time $T-\delta$, and then switches to the deterministic contract (3.6) of Lemma 3.4 started from $(\tau,\xi)$.
--   2. Take any continuous version $J$ of its stochastic integral and any Itô integral $\tilde I$ of the agent's effort $I^h(\theta;s,\tilde Z_s)$. Let $\tilde\tau$ be the agent's quitting time and let
--   $$
--   \tilde P=\int_t^{\tilde\tau}\big[I^h(\theta;r,\tilde Z_r)-\tilde\eta_r\big]\,dr+g(\tilde\tau)\mathbf 1_{\{\tilde\tau<T\}}
--   $$
--   be the principal's payoff in $J_1$ of (3.9). Then
--   $$
--   \mathbb E^{\theta,\tilde Z}\big[(g(t)-\tilde P)^+\big]\le\rho_0(\delta)+(\Lambda_0+C_0)\delta+\big(2K+(\Lambda_0+2C_0)T\big)\Big(c_1\sqrt\delta+\frac{e^{\Lambda_0^2T/2}\sqrt{2\delta}}{1/\Lambda_0-(1+\Lambda_1+3\Lambda_0)\delta}\Big),
--   $$
--   where $c_1=2\big((1+\Lambda_1+2\Lambda_0)+\Lambda_0\big)+2e^{2\Lambda_0^2}$.
--
--   The right-hand side tends to $0$ as $\delta\downarrow0$. This gives the estimate (4.14), $\underline u_0(t)-J_1(\theta;t,x,\tilde\eta,\tilde Z)\le C\rho_0(\delta)$ up to the $\sqrt\delta$ terms, for the contract (4.13) itself and under its own Girsanov measure $\mathbb P^{\theta,\tilde Z}$, not under $\mathbb P^{\theta,1}$.
--
--   **Formalization Note.** Expectations of positive parts are lower Lebesgue integrals in $[0,\infty]$. The process $\eta^n(\theta;\tau,\xi)$ is the platform's `eta36`, extended by $C_0$ after $T$. The quitting time is `hitTime`, and $\mathbb P^{\theta,\tilde Z}$ is `M.girsanov S t (M.alpha (fun _ _ => θ) Z̃) Ĩ`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, Lemma 4.7, the contract (4.13), the estimate (4.14) and its proof on pp. 42-43.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_concat_value_gap {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ) ∧
      ∃ ξ : Ω → ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        M.InA S θ t x
          (fun s ω => if s ≤ τ ω then M.C₀ else
            if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
          (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) ∧
        ∀ J Ĩ : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J →
          IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0))) Ĩ →
          ∫⁻ ω, ENNReal.ofReal (g t -
            ((∫ r in Icc (t : ℝ) (M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω),
              (M.Ih θ r ((fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) r.toNNReal ω) -
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀) r.toNNReal ω)) +
            (if M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω < M.T then
              g (M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω) else 0)))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ)
              (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0)) Ĩ)
          ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ) +
            ENNReal.ofReal (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
            (ENNReal.ofReal ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
                Real.sqrt δ) +
             ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
                (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) := by sorry
end DynPrincipalAgent.HJB
