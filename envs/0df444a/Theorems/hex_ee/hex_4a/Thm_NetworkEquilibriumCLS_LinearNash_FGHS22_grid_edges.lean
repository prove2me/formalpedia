-- Prove2me | Theorems.hex_ee.hex_4a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_grid_edges
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.grid_edges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:39:17.416539+00:00
-- url     : https://prove2.me/theorems/ee4a4b3b-2a9a-5c64-85dc-adbc3d51b97b
-- title:
--   Adjacent bicubic squares agree in value and gradient on their common edge (FGHS22 Lemma 4.2)
-- statement:
--   Let $D$ assign corner data (value $f$, slopes $f_x,f_y$) to every integer grid point, and let $f_{\square(i,j)}$ be the bicubic interpolant (Hermite form, $f_{xy}=0$) of the small square with lower-left corner $(i,j)$, written in local coordinates $(x,y)\in[0,1]^2$. Then for every $t\in\mathbb R$:
--
--   1. on the vertical edge shared by $\square(i,j)$ and $\square(i+1,j)$,
--   $$f_{\square(i,j)}(1,t)=f_{\square(i+1,j)}(0,t),$$
--   and the same holds for $\partial_xf$ and $\partial_yf$;
--   2. on the horizontal edge shared by $\square(i,j)$ and $\square(i,j+1)$,
--   $$f_{\square(i,j)}(t,1)=f_{\square(i,j+1)}(t,0),$$
--   and the same holds for $\partial_xf$ and $\partial_yf$.
--
--   This is the gluing step in the proof of Lemma 4.2: along a common edge the interpolant and both partial derivatives depend only on the data at the two shared corners. Hence the grid interpolation is continuously differentiable on all of $\mathbb R^2$, and it does not matter to which of two adjacent squares a point on their common edge is assigned.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Lemma 4.2 and its proof (p.40–41), Eq. (3)–(5)

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem grid_edges (D : ℤ → ℤ → Corner) (i j : ℤ) (t : ℝ) :
    ((gridSq D i j).f 1 t = (gridSq D (i + 1) j).f 0 t ∧
      (gridSq D i j).fx 1 t = (gridSq D (i + 1) j).fx 0 t ∧
      (gridSq D i j).fy 1 t = (gridSq D (i + 1) j).fy 0 t) ∧
    ((gridSq D i j).f t 1 = (gridSq D i (j + 1)).f t 0 ∧
      (gridSq D i j).fx t 1 = (gridSq D i (j + 1)).fx t 0 ∧
      (gridSq D i j).fy t 1 = (gridSq D i (j + 1)).fy t 0) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
