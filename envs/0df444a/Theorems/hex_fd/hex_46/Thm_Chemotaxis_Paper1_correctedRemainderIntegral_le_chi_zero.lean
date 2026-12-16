-- Prove2me | Theorems.hex_fd.hex_46.Thm_Chemotaxis_Paper1_correctedRemainderIntegral_le_chi_zero
-- name    : Chemotaxis.Paper1.correctedRemainderIntegral_le_chi_zero
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:38.663687+00:00
-- url     : https://prove2.me/theorems/fd467656-1cab-5a1c-b988-456cd505c882
-- title:
--   Conditional weighted remainder estimate at zero chemotactic sensitivity
-- statement:
--   Let $m\ge1$, $\alpha\ge1$, and $\gamma\ge1$ be real chemotactic flux, reaction, and signal production exponents, and assume that the real chemotactic sensitivity $\chi$ is zero. Take a real terminal time $T>0$. Let $u(\tau,x)$ and $v(\tau,x)$ be real population and signal fields on the whole spatial line. For every $0<\tau<T$ and $x\in\mathbb R$, assume $u$ is differentiable in time and space, $v$ is differentiable in space, and the zero-sensitivity equations hold in the pointwise form $\partial_\tau u=\partial_{xx}u+u(1-u^\alpha)$ and $\partial_{xx}v-v+u^\gamma=0$. Here $\partial_\tau$ is the time derivative and $\partial_{xx}$ denotes the iterated second spatial derivative.
--
--   Let $U$ and $V$ be real population and signal wave profiles on $\mathbb R$ with real speed $c>0$. Assume $U(x)>0$ for every $x$, $U''+cU'+U(1-U^\alpha)=0$, and $V''-V+U^\gamma=0$, with primes denoting spatial derivatives. Require $(U,V)\to(1,1)$ as $x\to-\infty$ and $(U,V)\to(0,0)$ as $x\to+\infty$. Fix a time $t\in(0,T)$, a real upper bound $M\ge0$, and any real weight exponent $\eta$. Define the moving-frame slices $\widetilde u(x)=u(t,x+ct)$ and $\widetilde v(x)=v(t,x+ct)$. Assume that $\widetilde u$, $\widetilde v$, $U$, and $V$ are twice continuously differentiable on $\mathbb R$, that $\widetilde u(x)$ and $U(x)$ belong to $[0,M]$ for every $x$, and that $e^{2\eta x}|\widetilde u(x)-U(x)|^2$ is Lebesgue integrable on $\mathbb R$.
--
--   Put $W(x)=e^{\eta x}(\widetilde u(x)-U(x))$. Let $R$ be the corrected lower-order population energy density at the selected time in the moving frame. At $\chi=0$ its only surviving term is $W^2$ multiplied by the corrected zeroth-order coefficient of the weighted population equation.
--
--   1. The density $R$ is Lebesgue integrable on $\mathbb R$.
--
--   2. Its integral satisfies
--
--   $$
--   \int_{\mathbb R}R(x)\,dx\le\bigl[\eta^2-c\eta+1+(\alpha+1)M^\alpha\bigr]\int_{\mathbb R}W(x)^2\,dx.
--   $$
--
--   This conditional result controls the whole-line lower-order remainder by the squared weighted population norm. The quantity $1+(\alpha+1)M^\alpha$ is the prescribed Lipschitz bound for the reaction on $[0,M]$. No sign condition is imposed on the full multiplier.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiZeroEnergyNatural.lean, lines 22-188, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.correctedRemainderIntegral_le_chi_zero
    (p : CMParams) (hchi : p.χ = 0) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2)) :
    let W := weightedPopulation eta (coMovingPath c u) U t
    let R := correctedRemainderDensity p eta c
      (coMovingPath c u) (coMovingPath c v) U W
      (weightedPopulationX eta (coMovingPath c u) U t)
      (weightedSignal eta (coMovingPath c v) V t)
      (weightedSignalX eta (coMovingPath c v) V t) t
    Integrable R ∧
      (∫ x : ℝ, R x) ≤
        (eta ^ 2 - c * eta + reactionLip p.α M) *
          ∫ x : ℝ, W x ^ 2 := by sorry
