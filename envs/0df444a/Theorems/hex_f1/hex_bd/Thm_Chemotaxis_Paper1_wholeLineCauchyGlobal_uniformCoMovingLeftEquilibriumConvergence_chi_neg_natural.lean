-- Prove2me | Theorems.hex_f1.hex_bd.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_neg_natural
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_neg_natural
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:27.077392+00:00
-- url     : https://prove2.me/theorems/f1bd49dc-8ac7-52a3-9c60-b3c6bb74cf41
-- title:
--   Conditional uniform convergence to the left equilibrium for negative chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be real exponents for chemotactic mobility, logistic damping, and signal production, respectively. Assume the chemotactic sensitivity satisfies $\chi<0$ and the stable wave regime requires $\alpha\le m+\gamma-1$. Let $c>0$ be a wave speed strictly above the corrected speed threshold for these parameters and let $\kappa=(c-\sqrt{c^2-4})/2$ be the exponential decay rate. The wave ceiling is $1$ in this regime.
--
--   Let $U,V$ be the density and signal profiles on $\mathbb R$. With primes denoting spatial derivatives, they satisfy $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ everywhere and tend to $(1,1)$ at $-\infty$ and $(0,0)$ at $+\infty$. Assume the strict bound $0<U(x)<\min\{1,e^{-\kappa x}\}$ for every $x\in\mathbb R$. Assume that $U$ is continuous and differentiable, $U'$ is continuous and differentiable and tends to zero at both infinities, and $V$ and $V'$ are differentiable. Require $V(x)\ge0$, $|V(x)|\le1$, and $|V'(x)|\le1$ for every $x$. Let the real right-tail comparison rate $\kappa_1$ satisfy $\kappa<\kappa_1<1$, and assume $e^{(\kappa_1-\kappa)x}(U(x)/e^{-\kappa x}-1)\to0$ as $x\to+\infty$.
--
--   Let $A,B$ be the concrete nonnegative stability coefficients for the parameters and let $\Delta(c,A,B)$ be the discriminant of the associated perturbed quadratic. Assume the real weight exponent $\eta$ satisfies $(c-A-\sqrt{\Delta(c,A,B)})/2<\eta<1/(1+|\chi|^{1/6})$. Let $u_0$ be nonnegative, bounded, and uniformly continuous on $\mathbb R$. Assume there is a real $\delta>0$ such that $u_0(x)\ge\delta$ for all sufficiently negative $x$, and assume that $e^{2\eta x}|u_0(x)-U(x)|^2$ is integrable over $\mathbb R$.
--
--   Write $u(t,x)$ for the density of the global whole-line Cauchy evolution from $u_0$ at real time $t$ and laboratory position $x$. Under the stated assumptions, the conditional conclusion is that for every real tolerance $\varepsilon>0$ there exist a real spatial cutoff parameter $R$ and a real time threshold $T$ such that for every real time $t$ and moving coordinate $z$,
--
--   $$
--   t\ge T\ \text{and}\ z\le -R\quad\Longrightarrow\quad |u(t,z+ct)-1|<\varepsilon.
--   $$
--
--   The result gives uniform proximity of the density to the equilibrium value $1$ on a moving left half-line at all sufficiently late times.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiNegLeftEquilibriumNatural.lean, lines 132-416, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_38.hex_3f.Def_Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_neg_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀) := by sorry
