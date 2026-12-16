-- Prove2me | Theorems.hex_f1.hex_75.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_pos
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_pos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:21.327626+00:00
-- url     : https://prove2.me/theorems/f175a044-ec3c-54c0-b591-60c9d1678114
-- title:
--   Conditional existence of a compatible lower plateau barrier at a prescribed positive time
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be real exponents for chemotactic mobility, logistic damping, and signal production, respectively. Assume the chemotactic sensitivity $\chi$ satisfies $0<\chi<1/2$ and $\chi<\chi_*$, where $\chi_*$ is the small-sensitivity threshold of the stable wave regime, and assume $\alpha=m+\gamma-1$. Let the wave speed $c>0$ be strictly above the corrected speed threshold for these parameters. Set $\kappa=(c-\sqrt{c^2-4})/2$ and $M=(1-\chi)^{-1/\alpha}$, the wave decay rate and wave ceiling, respectively. Choose a real trapping height $Q$ with $1\le Q$ and $\chi Q^\gamma<1$. Let $F\colon\mathbb R\to\mathbb R$ be an arbitrary function prescribing a strict lower bound on the barrier parameter. Let $\kappa_1$, $\eta$, and $b$ be real numbers denoting the right-tail comparison rate, the weight exponent, and the rate cap, respectively. Assume $\kappa<\kappa_1$, $\kappa<\eta<1$, and $\kappa<b\le\min\{(1+\alpha)\kappa,\min\{m\kappa+1/2,1\}\}$. Fix a real time $t_0>0$.
--
--   Let $U,V$ be the density and signal profiles on $\mathbb R$. With primes denoting spatial derivatives, they satisfy $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ everywhere and tend to $(1,1)$ at $-\infty$ and $(0,0)$ at $+\infty$. Assume $0<U(x)\le\min\{M,e^{-\kappa x}\}$ for every $x\in\mathbb R$ and $e^{(\kappa_1-\kappa)x}(U(x)/e^{-\kappa x}-1)\to0$ as $x\to+\infty$. Assume that $U$ is continuous and differentiable, $U'$ is continuous and differentiable and tends to zero at both infinities, and $V$ and $V'$ are differentiable. Require $V(x)\ge0$, $|V(x)|\le M^\gamma$, and $|V'(x)|\le M^\gamma$ for every $x$.
--
--   Let $u_0$ be nonnegative, bounded, and uniformly continuous on $\mathbb R$. Assume there is a real $\delta>0$ such that $u_0(x)\ge\delta$ for all sufficiently negative $x$, and assume that $e^{2\eta x}|u_0(x)-U(x)|^2$ is integrable over $\mathbb R$. Write $u(t,x)$ for the density of the global whole-line Cauchy evolution from $u_0$ at time $t$ and position $x$. For a chosen secondary rate $\widetilde\kappa$ and real barrier parameter $D$, write $L_{\kappa,\widetilde\kappa,D}$ for the lower plateau profile. It agrees with the unflattened lower barrier to the right of the joining point and equals the value of that barrier at the joining point everywhere at or to its left.
--
--   Under these hypotheses the result is conditional. There exist real numbers $\widetilde\kappa$ and $D$ with all of the following properties.
--
--   1. The rate satisfies $\kappa<\widetilde\kappa<\min\{\kappa_1,\eta,b,2\kappa\}$. The lower-barrier admissibility conditions at normalization height $1$ also hold. These require $0<\kappa<1$, $\kappa<\widetilde\kappa\le\min\{(1+\alpha)\kappa,\min\{m\kappa+1/2,1\}\}$, a normalization height at least $1$, $c=\kappa+\kappa^{-1}$, $0\le\chi<\min\{1/2,\chi_*\}$, and $\alpha=m+\gamma-1$.
--   2. The barrier parameter satisfies $1\le D$ and $F(\widetilde\kappa)<D$.
--   3. The same profile is bounded above by both the admissible constant height of the positive-sensitivity trap and the density at the prescribed time in the moving frame.
--
--   $$
--   L_{\kappa,\widetilde\kappa,D}(x)\le\min\left\{1,\frac{1-\chi Q^\gamma}{2(1-\chi)}\right\},\qquad L_{\kappa,\widetilde\kappa,D}(x)\le u(t_0,x+ct_0)\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The result provides a lower comparison profile that meets the trap height restriction and lies below the moving density at a single prescribed time.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosPlateauPersistence.lean, lines 907-1051, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_aa.hex_93.Def_Chemotaxis_Paper1_WholeLineChiPosPlateauPersistence
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_pos
    (p : CMParams) (hstable : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    (Bfun : ℝ → ℝ) {Q c kappaOne eta cap t₀ : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hQ : 1 ≤ Q) (hQtrap : p.χ * Q ^ p.γ < 1)
    (hkappaOne : kappa c < kappaOne) (heta : kappa c < eta)
    (heta_one : eta < 1) (hcap : kappa c < cap)
    (hcapRange :
      cap ≤ min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1))
    (ht₀ : 0 < t₀)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hu₀left : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ kappaTilde D : ℝ,
      kappa c < kappaTilde ∧
      kappaTilde < kappaOne ∧
      kappaTilde < eta ∧
      kappaTilde < cap ∧
      kappaTilde < 2 * kappa c ∧
      PositivePaperLemma42ExactConditions
        p c (kappa c) kappaTilde 1 ∧
      1 ≤ D ∧
      Bfun kappaTilde < D ∧
      (∀ x, lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        chiPosTrapPlateauFloor p Q) ∧
      ∀ x, lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        coMovingPath c (wholeLineCauchyGlobalU p u₀) t₀ x := by sorry
