-- Prove2me | Theorems.hex_e5.hex_6b.Thm_Sublemma_MO_mo_352095
-- name    : Sublemma.MO.mo_352095
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:44.389622+00:00
-- url     : https://prove2.me/theorems/e56ba10d-4202-526f-ab70-83eae3cf30af
-- title:
--   Axis-parallel and slope-1 rectangles in an n-by-n grid of points
-- statement:
--   # Axis-parallel and slope-1 rectangles in an n-by-n grid of points
--
--   The question counts rectangles whose four vertices lie in an `n × n` square grid of points
--   (OEIS A085582). It states that the number of axis-parallel (slope 0) rectangles is
--   `C(n,2)^2` and that the number of rectangles of slope 1 (sides in the directions `(1,1)` and
--   `(1,-1)`) is `n (n-1)^2 (n-2) / 12`.
--
--   Formalization. The grid is `{0..n-1}²` (a point is a pair of naturals). A labelled rectangle is an
--   ordered cyclic labelling `(p, q, r, s)` of the four vertices of a (non-degenerate) rectangle:
--   `p + r = q + s` (the diagonals `pr` and `qs` bisect each other), the diagonals have equal length,
--   and the four points are pairwise distinct. Every rectangle has exactly `8` such labellings
--   (4 starting vertices and 2 orientations), so the number of rectangles is the number of labelled
--   rectangles divided by `8`. A labelled rectangle has slope 0 when the side `pq` is horizontal or
--   vertical, and slope 1 when the side `pq` has direction `(1,1)` or `(1,-1)`.
--   The theorem checks both counts for the grids `n = 2, 3, 4`:
--   `8 * C(n,2)^2` labelled axis-parallel rectangles and `8 * n (n-1)^2 (n-2) / 12`
--   labelled slope-1 rectangles (stated as `12 *` count `= 8 n (n-1)^2 (n-2)`).
--   The general formulas for all `n`, and the question's request for a formula for all slopes, are
--   not formalized.
--
--   Source: https://mathoverflow.net/questions/352095
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/352095

import Mathlib
import Definitions.hex_7a.hex_34.Def_Sublemma_Rem_mo_352095

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_352095 : ∀ n ∈ Finset.Icc 2 4,
    labelled n axisSide = 8 * (n.choose 2) ^ 2 ∧
    12 * labelled n diagSide = 8 * (n * (n - 1) ^ 2 * (n - 2)) := by sorry
end Sublemma.MO
