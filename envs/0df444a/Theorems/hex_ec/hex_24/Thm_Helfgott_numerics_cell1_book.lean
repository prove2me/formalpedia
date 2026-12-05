-- Prove2me | Theorems.hex_ec.hex_24.Thm_Helfgott_numerics_cell1_book
-- name    : Helfgott.numerics_cell1_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T08:58:28.408184+00:00
-- url     : https://prove2.me/theorems/ec24e10a-2252-56a0-b1a7-b606079a80b5
-- title:
--   Numerical certificate cell 1 (book normalisation)
-- statement:
--   ## Numerical certificate cell 1 of the repaired minor-arc bound
--
--   The finite cell decomposition of `numerics_M` (calr3/ternary-goldbach, `MinorArcs/NumericsCells.lean`) covers $x$ in the interval $[1470000000000000000000000000,\ 4900000000000000000000000000]$. In this range an explicit $r_2$ satisfies the range conditions and $\mathrm{Mexpr}(x,r_2)\le 1.007$. The external proof is a finite `norm_num` computation with explicit Taylor bounds on `Real.log`.
--
--   This node is one cell of the top-level statement `Helfgott.numerics_M_book`; the full claim follows by resolving all nine cells together with the asymptotic cell.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsCells.lean: cell1.

import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib

namespace Helfgott

theorem numerics_cell1_book (x : ℝ) (hx1 : (1470000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (4900000000000000000000000000 : ℝ)) :
    NumericsGoal x := by sorry

end Helfgott
