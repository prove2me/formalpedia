-- Prove2me | Theorems.hex_dc.hex_09.Thm_EthierKurtz_K2aux_mart_zero
-- name    : EthierKurtz.K2aux.mart_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:40.273606+00:00
-- url     : https://prove2.me/theorems/dc09ba65-c712-463e-994c-34e7afcdff86
-- title:
--   Grid martingale sums in the Taylor expansion have mean zero
-- statement:
--   Let $M^1,\dots,M^d$ be martingales and $A^{ij}$ processes such that each $M^iM^j-A^{ij}$ is a martingale. Let $F\in\mathcal F_0$ be such that off $F$ all processes are constant in time, and assume $\mathbf 1_FA^{ij}_u$ is integrable. Let $g_k=s+k\frac{t-s}{N}$ be the grid points, and let $c^1_{k,i}$ and $c^2_{k,ij}$ be $\mathcal F_{g_k}$-measurable random coefficients bounded by a constant $C$. Writing $\Delta M^i_k=M^i_{g_{k+1}}-M^i_{g_k}$ and $\Delta A^{ij}_k=A^{ij}_{g_{k+1}}-A^{ij}_{g_k}$, the random variable
--
--   $$
--   \mathcal M=\sum_{k=0}^{N-1}\Big(\sum_i c^1_{k,i}\,\Delta M^i_k+\tfrac12\sum_{i,j}c^2_{k,ij}\big(\Delta M^i_k\Delta M^j_k-\Delta A^{ij}_k\big)\Big)
--   $$
--
--   is integrable and $\mathbb E[\mathcal M]=0$.
--
--   This is the martingale part of the second-order Taylor expansion of $f(X)$ on the grid, with coefficients $c^1=\partial_if(X_{g_k})$ and $c^2=\partial_{ij}f(X_{g_k})$ (multiplied by an $\mathcal F_s$-measurable test function). Its expectation vanishes.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem mart_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (Mh : Fin d → ℝ≥0 → Ω → ℝ) (Ah : Fin d → Fin d → ℝ≥0 → Ω → ℝ) (F : Set Ω)
    (hF : MeasurableSet[ℱ 0] F)
    (hMF : ∀ i u w, w ∉ F → Mh i u w = Mh i 0 w)
    (hAF : ∀ i j u w, w ∉ F → Ah i j u w = Ah i j 0 w)
    (hMm : ∀ i, Martingale (Mh i) ℱ P)
    (hYm : ∀ i j, Martingale (fun u w => Mh i u w * Mh j u w - Ah i j u w) ℱ P)
    (hAint : ∀ i j u, Integrable (F.indicator (Ah i j u)) P)
    (s t : ℝ≥0) (N : ℕ) (c1 : ℕ → Fin d → Ω → ℝ) (c2 : ℕ → Fin d → Fin d → Ω → ℝ)
    (hc1 : ∀ k i, StronglyMeasurable[ℱ (gp s t N k)] (c1 k i)) (C : ℝ)
    (hc1b : ∀ k i w, |c1 k i w| ≤ C)
    (hc2 : ∀ k i j, StronglyMeasurable[ℱ (gp s t N k)] (c2 k i j))
    (hc2b : ∀ k i j w, |c2 k i j w| ≤ C) :
    Integrable (fun w => ∑ k ∈ Finset.range N, (∑ i, c1 k i w *
      (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) +
      (1 / 2) * ∑ i, ∑ j, c2 k i j w *
        ((Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) *
          (Mh j (gp s t N (k + 1)) w - Mh j (gp s t N k) w) -
          (Ah i j (gp s t N (k + 1)) w - Ah i j (gp s t N k) w)))) P ∧
    ∫ w, ∑ k ∈ Finset.range N, (∑ i, c1 k i w * (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) +
      (1 / 2) * ∑ i, ∑ j, c2 k i j w *
        ((Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) *
          (Mh j (gp s t N (k + 1)) w - Mh j (gp s t N k) w) -
          (Ah i j (gp s t N (k + 1)) w - Ah i j (gp s t N k) w))) ∂P = 0 := by sorry
