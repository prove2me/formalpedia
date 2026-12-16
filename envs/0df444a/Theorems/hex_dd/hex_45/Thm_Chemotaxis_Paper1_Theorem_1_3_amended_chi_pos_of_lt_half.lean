-- Prove2me | Theorems.hex_dd.hex_45.Thm_Chemotaxis_Paper1_Theorem_1_3_amended_chi_pos_of_lt_half
-- name    : Chemotaxis.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:10.890897+00:00
-- url     : https://prove2.me/theorems/dd45a7fc-ecb6-5475-b8bf-cbf62793e66e
-- title:
--   Corrected conditional uniqueness of chemotaxis traveling waves for positive sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, the logistic reaction, and the signal source, respectively. Let $\chi$ be the chemotactic sensitivity and assume $0<\chi<1/2$. In this positive-sensitivity range, the required stable-wave parameter regime is $\alpha=m+\gamma-1$ and $\chi<\min\{1,(2m+2\gamma)/(m^2+m+2\gamma)\}$. The conditional result has two conclusions.
--
--   1. There exist a real-valued threshold family $C$ on $\mathbb R$ and nonnegative real constants $A,B$. With $m,\alpha,\gamma$ fixed and $s$ denoting the sensitivity argument of $C$, there exist $K>0$ and $\delta>0$ such that every real $s$ with $|s|<\delta$ satisfies $|C(s)-(\gamma+\gamma^{-1})|\le K|s|^{1/6}$. At the specified sensitivity $\chi$, the threshold satisfies $C(\chi)\ge 1+|\chi|^{1/6}+(1+|\chi|^{1/6})^{-1}$ and $C(\chi)\ge A+2\sqrt{1+B}$. For every real speed $c>C(\chi)$, the parameter-dependent stability weight cap $W$ lies strictly between the two roots $r_-(c)$ and $r_+(c)$, where
--   $$
--   r_\pm(c)=\frac{c-A\pm\sqrt{(c-A)^2-4(1+B)}}{2},\qquad r_-(c)<W<r_+(c).
--   $$
--
--   2. For every real speed $c>C(\chi)$ and every two pairs of real-valued profiles $(U_1,V_1)$ and $(U_2,V_2)$ on $\mathbb R$, suppose both pairs satisfy the following wave, regularity, and tail conditions. For each index $i\in\{1,2\}$, $U_i$ is the population profile, $V_i$ is the signal profile, $c>0$, and $U_i(x)>0$ for every wave coordinate $x\in\mathbb R$. Primes denote derivatives with respect to $x$. At every $x\in\mathbb R$ the profiles satisfy
--   $$
--   U_i''+cU_i'-\chi(U_i^mV_i')'+U_i(1-U_i^\alpha)=0,\qquad V_i''-V_i+U_i^\gamma=0.
--   $$
--   The pair tends to $(1,1)$ as $x\to-\infty$ and to $(0,0)$ as $x\to+\infty$. Both profiles are differentiable everywhere, $U_i$ is continuous, $U_i'$ is continuous and differentiable everywhere, and $V_i'$ is differentiable everywhere. Also $U_i'(x)\to0$ as $x\to\pm\infty$. Set $M=(1/(1-\chi))^{1/\alpha}$ and $\kappa(c)=(c-\sqrt{c^2-4})/2$. At every $x\in\mathbb R$, require $V_i(x)\ge0$, $|V_i(x)|\le M^\gamma$, $|V_i'(x)|\le M^\gamma$, and $0<U_i(x)<\min\{M,e^{-\kappa(c)x}\}$. If there exists a single real exponent $\eta$ with $r_-(c)<\eta<1$ such that both population profiles satisfy
--   $$
--   \lim_{x\to+\infty}e^{(\eta-\kappa(c))x}\left(\frac{U_i(x)}{e^{-\kappa(c)x}}-1\right)=0\qquad(i\in\{1,2\}),
--   $$
--   then the two pairs agree pointwise,
--   $$
--   U_1(x)=U_2(x)\quad\text{and}\quad V_1(x)=V_2(x)\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The result supplies a speed threshold and a strict root interval containing the stability weight cap. In the corrected uniqueness criterion, the common right-tail exponent must exceed the lower perturbed root and remain below $1$. The conclusion is pointwise uniqueness at a fixed speed for profiles with the prescribed right-tail normalization, not existence of such profiles.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.3, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/Theorem13ChiPosNatural.lean, lines 28-116, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) := by sorry
