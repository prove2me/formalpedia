-- Prove2me | Theorems.hex_f3.hex_22.Thm_Chemotaxis_Paper1_paperWaveOperator_lowerBarrierRaw_nonneg_chiPos_scaled
-- name    : Chemotaxis.Paper1.paperWaveOperator_lowerBarrierRaw_nonneg_chiPos_scaled
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:36:15.265337+00:00
-- url     : https://prove2.me/theorems/f322971e-4d95-5628-9ee6-1211b04e0c0b
-- title:
--   Conditional scaled lower-barrier inequality for small nonnegative sensitivity
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real chemotaxis parameter tuple, with $m,\alpha,\gamma\ge 1$. Define the sensitivity threshold $\chi_* = \min\{1,(2m+2\gamma)/(m^2+m+2\gamma)\}$. Assume $0\le\chi<\min\{1/2,\chi_*\}$ and $\alpha=m+\gamma-1$. For real decay rates $\kappa$ and $\widetilde\kappa$, require $0<\kappa<1$, $\kappa<\widetilde\kappa$, and $\widetilde\kappa\le\min\{(1+\alpha)\kappa,m\kappa+1/2,1\}$. The real wave speed is $c=\kappa+\kappa^{-1}$, and the normalization level in these structural conditions is one.
--
--   Let $Q\ge 1$ be a real trapping scale and $T$ a real time horizon. Let $q$ be a real-valued function of real time and space. For every $s\in[0,T]$, assume that $q(s,\cdot)$ is continuous and uniformly bounded on $\mathbb R$ and that $0\le q(s,y)\le U_{\kappa,Q}^{\mathrm{sc}}(y)$ for every $y\in\mathbb R$, where $U_{\kappa,Q}^{\mathrm{sc}}$ is the scaled upper barrier at rate $\kappa$ and scale $Q$. Require a real amplitude $D\ge 1$ with $D>(1+|\chi|K_{p,Q,\kappa,\widetilde\kappa})/d_{c,\widetilde\kappa}$, where $K_{p,Q,\kappa,\widetilde\kappa}$ is the scaled subsolution constant and $d_{c,\widetilde\kappa}$ is the speed denominator. Set $W(y)=e^{-\kappa y}-De^{-\widetilde\kappa y}$. At any $t\in[0,T]$, let $V$ be the frozen elliptic Green potential of $q(t,\cdot)^\gamma$ for the kernel $e^{-|y|}/2$. Under these assumptions, for every real $x>\log D/(\widetilde\kappa-\kappa)$ one has
--
--   $$
--   \left[W''+cW'-\chi mW^{m-1}V'W'+W\bigl(1-\chi W^{m-1}V-W^\alpha+\chi W^{m+\gamma-1}\bigr)\right](x)\ge 0,
--   $$
--
--   where primes denote spatial derivatives and $\log$ is the natural logarithm.
--
--   This conditional inequality supplies the lower-barrier sign of the frozen wave residual on the positive branch of the untruncated profile under the stated sensitivity and exponent restrictions. It applies at every time in the trapping interval and does not cover the zero crossing.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosPlateauPersistence.lean, lines 140-291, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.paperWaveOperator_lowerBarrierRaw_nonneg_chiPos_scaled
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D)) :
    0 ≤ paperWaveOperator p c (q t)
      (lowerBarrierRaw kappa kappaTilde D) x := by sorry
