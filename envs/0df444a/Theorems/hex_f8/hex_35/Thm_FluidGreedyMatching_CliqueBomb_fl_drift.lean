-- Prove2me | Theorems.hex_f8.hex_35.Thm_FluidGreedyMatching_CliqueBomb_fl_drift
-- name    : FluidGreedyMatching.CliqueBomb.fl_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:35.145061+00:00
-- url     : https://prove2.me/theorems/f835aa77-9c5c-4203-96d9-3ce87b145e2c
-- title:
--   Exact one-step drift of the eight Double-Bomb counters under MRG
-- statement:
--   Let $G=G_n^{\kappa}(\sigma)$ be the Double-Bomb graph and $(U,M)$ a regular MRG state (every active hub has its antenna active and selected edges have inactive endpoints) with at least one active hub on each side. Write $c=(H_X,H_Y,W_X,W_Y,N_{11},N_{10},N_{01},|M|)$ for its counters, $k=1$ if the hub classes are cliques and $k=0$ otherwise, $|U|=H_X+H_Y+W_X+W_Y+2N_{11}+N_{10}+N_{01}$, and
--   $$d_X=1+k(H_X-1)+H_Y+N_{11}+N_{10},\qquad d_Y=1+k(H_Y-1)+H_X+N_{11}+N_{01}$$
--   (the numbers of active neighbors of an active $X$- resp. $Y$-hub). Then the expected one-step increments are, for example,
--   $$|U|\,\mathbb E[\Delta H_X]=-2H_X-\frac{kH_X(H_X-1)}{d_X}-\frac{H_XH_Y}{d_Y}-\frac{N_{11}H_X}{H_X+1}-N_{10},$$
--   $$|U|\,\mathbb E[\Delta N_{11}]=-\frac{H_XN_{11}}{d_X}-\frac{H_YN_{11}}{d_Y}-2N_{11},\qquad |U|\,\mathbb E[\Delta |M|]=2H_X+2H_Y+2N_{11}+N_{10}+N_{01},$$
--   $$|U|\,\mathbb E[\Delta W_X]=-\frac{H_X}{d_X}-W_X,\qquad |U|\,\mathbb E[\Delta N_{10}]=\frac{H_YN_{11}}{d_Y}+\frac{N_{11}H_Y}{H_Y+1}-\frac{H_XN_{10}}{d_X}-N_{10},$$
--   and symmetrically for $H_Y,W_Y,N_{01}$; all eight coordinates are recorded in the definition of the exact drift.
--
--   This is the exact form of the transition table of the count chain; it shows that the conditional mean increment is a function of the counters.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Lemma 5.1 (C1)-(C2), pp. 23-24, Table 3

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_drift (σ : ℝ) (κ : Bool) (n : ℕ)
    (S : RunState (BombVertex n (satellites σ n))) (hS : BombInv S)
    (h0 : 1 ≤ hubClassCount S.1 0) (h1 : 1 ≤ hubClassCount S.1 1) (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none S) (fun S' => bombCounts S' i) - bombCounts S i =
      exactDrift κ (bombCounts S) i := by sorry

end FluidGreedyMatching.CliqueBomb
