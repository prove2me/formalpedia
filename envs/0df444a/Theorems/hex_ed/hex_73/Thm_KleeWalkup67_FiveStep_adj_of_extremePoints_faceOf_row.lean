-- Prove2me | Theorems.hex_ed.hex_73.Thm_KleeWalkup67_FiveStep_adj_of_extremePoints_faceOf_row
-- name    : KleeWalkup67.FiveStep.adj_of_extremePoints_faceOf_row
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:11:27.038108+00:00
-- url     : https://prove2.me/theorems/ed73d979-a044-5203-8aa0-964229d35d3f
-- title:
--   The two vertices of an edge are adjacent
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation and $p \ne q$ two extreme points of the row face $F_i = \{x \in P : \langle c_i, x\rangle = e_i\}$. Then $p$ and $q$ are adjacent in $P$: the segment $[p, q]$ is an extreme subset of $P$.
--
--   Proof. $F_i$ is a compact convex subset of the plane with exactly two extreme points $p, q$ (`ncard_extremePoints_faceOf_row`). By Krein–Milman (`closure_convexHull_extremePoints`) the convex hull of the extreme points is dense in $F_i$; the convex hull of $\{p, q\}$ is the segment $[p, q]$, which is compact, hence closed. So $F_i = [p, q]$. A face of an H-polyhedron is an extreme subset (if a point of the face is a strict convex combination of two points of the polyhedron, both endpoints are tight in every defining row), so $[p, q]$ is extreme in $P$, which is exactly `Adj`.
-- source:
--   Derived statement, reduction over the Proved platform theorem KleeWalkup67.FiveStep.ncard_extremePoints_faceOf_row (two extreme points per edge) and Mathlib's Krein-Milman theorem closure_convexHull_extremePoints: for a compact convex set the convex hull of its extreme points is dense, hence equal to it, so the edge is the segment between its two extreme points and that segment is a face. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem adj_of_extremePoints_faceOf_row {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) (i : Fin n) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Set.extremePoints ℝ (faceOf c e {i}))
    (hq : q ∈ Set.extremePoints ℝ (faceOf c e {i})) (hpq : p ≠ q) :
    Hirsch.Adj (Hirsch.Hpoly c e) p q := by
  sorry

end KleeWalkup67.FiveStep
