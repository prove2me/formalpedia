-- Prove2me | Theorems.hex_fd.hex_32.Thm_GeneralRelativity_adaptedRicci_spatial
-- name    : GeneralRelativity.adaptedRicci_spatial
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T20:28:38.141354+00:00
-- url     : https://prove2.me/theorems/fd32bca2-36cf-5d06-aa22-5594fa3589d0
-- title:
--   Spatial part of the Ricci tensor of a slicing
-- statement:
--   For a metric in adapted coordinates (lapse one, vanishing shift, $g_{tt}=-1$, $g_{ti}=0$, $g_{ij}=h_{ij}$) with inverse $g^{tt}=-1$, $g^{ti}=0$, $g^{ij}=h^{ij}$, extrinsic curvature $K_{ij}=-\tfrac12\partial_th_{ij}$ and trace $K=K^{i}{}_{i}$, the spatial components of the four-dimensional Ricci tensor are $${}^{4}R_{ij} = {}^{3}R_{ij} - \partial_t K_{ij} + K\,K_{ij} - 2K_{im}K^{m}{}_{j}.$$ This is the evolution equation for the extrinsic curvature read backwards: with the Gauss relation contracted and the Codazzi-Mainardi relation used for the remaining terms, it relates the curvature of the slice to the time derivative of $K$. It holds wherever the coordinate derivatives exist.
-- source:
--   Wald, General Relativity (1984), §10.2; Poisson, A Relativist's Toolkit (2004), §3.3; source file Gravitation/AdaptedSlicing.lean of the Physlib gravity branch

import Mathlib
import Definitions.hex_72.hex_bb.Def_AdaptedSlicing

theorem GeneralRelativity.adaptedRicci_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedRicci (adaptedMetric h) ginv x (Fin.succ i) (Fin.succ j)
      = spatialRicci h hinv x i j
        - chartDeriv 0 (fun y => extrinsicCurvature h ginv y i j) x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m)
            * extrinsicCurvature h ginv x i j
        - 2 * ∑ m,
            extrinsicCurvature h ginv x i m * extrinsicCurvatureMixed h ginv hinv x m j := by sorry
