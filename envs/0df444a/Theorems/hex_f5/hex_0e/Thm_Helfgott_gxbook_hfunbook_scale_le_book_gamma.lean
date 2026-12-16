-- Prove2me | Theorems.hex_f5.hex_0e.Thm_Helfgott_gxbook_hfunbook_scale_le_book_gamma
-- name    : Helfgott.gxbook_hfunbook_scale_le_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:23:46.212507+00:00
-- url     : https://prove2.me/theorems/f50e1e82-194d-594b-bd82-7b14c9261d09
-- title:
--   [gamma] Scale transfer for the book level functions g and h
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.gxbook_hfunbook_scale_le_book. Scale transfer for the two branches of the level function. Let $y>0$ with $y\ge e^9$, $w>0$, $n\le y^{1/3}/6$ and $670\le\min(1,w)n$. Then
--   $$g_{wy}(\min(1,w)n)\ \le\ g_y(n)\cdot\max(1,1/w),\qquad h(wy)\ \le\ h(y)\cdot\max(1,1/w),$$
--   with $g$, $h$ the book's closed forms (so both are bounded by the level-$y$ values up to the scale factor $\max(1,1/w)$). This is the inequality that lets a single level-$n$ value $g_y(n)$ control every intermediate scale $wy$ for $w_0\le w\le 1$ in the Mellin average; it reduces to the monotonicity of $F_r$, $L_g$ and $R$ together with elementary power inequalities.
-- source:
--   True-gamma mirror of Helfgott.gxbook_hfunbook_scale_le_book; calr3/ternary-goldbach, MinorArcs/LinftyLevels.lean (gx_scale_le, hfun_scale_le, gx_scale_le_of_le_one, gx_scale_le_of_one_le)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem gxbook_hfunbook_scale_le_book_gamma (y n w : ℝ) (hy : 0 < y) (h9 : rexp 9 ≤ y)
    (hw : 0 < w) (hn : 670 ≤ min 1 w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (min 1 w * n) ≤ gxbook y n * max 1 (1 / w) ∧
      hfunbook (w * y) ≤ hfunbook y * max 1 (1 / w) := by sorry

end Helfgott
