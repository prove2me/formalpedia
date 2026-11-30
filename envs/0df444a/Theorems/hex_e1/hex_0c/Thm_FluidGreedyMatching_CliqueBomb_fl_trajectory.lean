-- Prove2me | Theorems.hex_e1.hex_0c.Thm_FluidGreedyMatching_CliqueBomb_fl_trajectory
-- name    : FluidGreedyMatching.CliqueBomb.fl_trajectory
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:48.379119+00:00
-- url     : https://prove2.me/theorems/e10c0dfc-1e9b-4ddf-9014-5562c0e957db
-- title:
--   Step-time parametrization of the clique Double-Bomb trajectory
-- statement:
--   For every $R>1$ there are $T\in(0,6]$, $K\ge0$ and a curve $\zeta:\mathbb R\to\mathbb R^8$ such that
--
--   1. $\zeta(0)=(1,1,1,1,1,0,0,0)$ and $\zeta(T)=Z(R)$, the explicit trajectory at $r=R$;
--   2. for $\tau\in[0,T]$ all coordinates of $\zeta(\tau)$ lie in $[0,2]$ and both hub coordinates are at least $h(R)$;
--   3. $\zeta$ is $K$-Lipschitz on $[0,T]$;
--   4. $\zeta$ follows the step-time drift $F$ to second order: for $0\le\tau\le\tau+\delta\le T$,
--   $$\|\zeta(\tau+\delta)-\zeta(\tau)-\delta F(\zeta(\tau))\|\le K\delta^2.$$
--
--   This is the trajectory $z(\tau)=\bar z(s(\tau))$ of the proof of Lemma 3.1, obtained by the time change $d\tau=u\,ds$.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, proof of Lemma 3.1 (time change τ(s)=∫u), p. 12, and Lemma 5.1 (C3)

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_trajectory (R : ℝ) (hR : 1 < R) :
    ∃ (T K : ℝ) (ζ : ℝ → Vec 8), 0 < T ∧ T ≤ 6 ∧ 0 ≤ K ∧
      ζ 0 = ![1, 1, 1, 1, 1, 0, 0, 0] ∧ ζ T = trajR R ∧
      (∀ τ ∈ Set.Icc 0 T, (∀ i, 0 ≤ ζ τ i ∧ ζ τ i ≤ 2) ∧
        hubAsRatio R ≤ ζ τ 0 ∧ hubAsRatio R ≤ ζ τ 1) ∧
      (∀ τ ∈ Set.Icc 0 T, ∀ τ' ∈ Set.Icc 0 T, ‖ζ τ - ζ τ'‖ ≤ K * |τ - τ'|) ∧
      (∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → τ + δ ≤ T →
        ‖ζ (τ + δ) - ζ τ - δ • limDrift true (ζ τ)‖ ≤ K * δ ^ 2) := by sorry

end FluidGreedyMatching.CliqueBomb
