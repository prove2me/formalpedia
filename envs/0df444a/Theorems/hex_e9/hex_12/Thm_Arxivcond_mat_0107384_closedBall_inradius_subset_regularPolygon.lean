-- Prove2me | Theorems.hex_e9.hex_12.Thm_Arxivcond_mat_0107384_closedBall_inradius_subset_regularPolygon
-- name    : Arxivcond_mat_0107384.closedBall_inradius_subset_regularPolygon
-- status  : Proved
-- author  : @DerDachDecker
-- created : 2026-11-28T13:30:24.373053+00:00
-- url     : https://prove2.me/theorems/e912fbc5-84d3-48c8-8e14-b909a7ee9bd6
-- title:
--   A regular $n$-gon contains its inscribed disk of radius $r\cos(\pi/n)$
-- statement:
--   Let $c\in\mathbb{R}^2$, $\theta\in\mathbb{R}$, $n\ge 3$ and $r\ge 0$, and let $P_n(r)$ be the closed regular $n$-gon with centre $c$ and vertices $c+r(\cos(\theta+2\pi k/n),\sin(\theta+2\pi k/n))$, $k=0,\dots,n-1$ (the convex hull of these points). Then $P_n(r)$ contains the closed disk $\bar B(c, r\cos(\pi/n))$: the inradius (apothem) of a regular $n$-gon with circumradius $r$ is $r\cos(\pi/n)$, since every side lies at distance exactly $r\cos(\pi/n)$ from the centre.
-- source:
--   Tuncer, How round is round?, arXiv:cond-mat/0107384v3 (2002), Sec. 4, Fig. 4, PDF p. 8: the regular polygons inscribed in a circle of radius r; standard elementary geometry (the inradius, or apothem, of a regular n-gon of circumradius r is r cos(pi/n)). Supporting lemma for part 5 of Arxivcond_mat_0107384.regular_polygon_radius

import Mathlib
import Definitions.hex_13.hex_19.Def_Arxivcond_mat_0107384_Basic

open MeasureTheory

namespace Arxivcond_mat_0107384

theorem closedBall_inradius_subset_regularPolygon (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ)
    (hr : 0 ≤ r) :
    Metric.closedBall c (r * Real.cos (Real.pi / n)) ⊆ regularPolygon n c r θ := by sorry

end Arxivcond_mat_0107384
