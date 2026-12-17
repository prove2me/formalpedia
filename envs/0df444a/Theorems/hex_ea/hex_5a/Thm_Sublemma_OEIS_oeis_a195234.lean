-- Prove2me | Theorems.hex_ea.hex_5a.Thm_Sublemma_OEIS_oeis_a195234
-- name    : Sublemma.OEIS.oeis_a195234
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:09.83656+00:00
-- url     : https://prove2.me/theorems/ea5ad304-3841-52ca-b34c-2afcbc9e31b8
-- title:
--   A195234: Number of lower triangles of a 4 X 4 0..n array with each element differing from all of its diagonal, vertic...
-- statement:
--   # A195234: Number of lower triangles of a 4 X 4 0..n array with each element differing from all of its diagonal, vertical, antidiagonal and horizontal neighbors by one or less.
--
--   Source: https://oeis.org/A195234
--   Credit: @ivillar
--
--   Status: open conjecture (Colin Barker, May 06 2018). The entry records, as conjectures:
--   * G.f.: x*(1024 + 1103*x + 150*x^2) / (1 - x)^2.
--   * a(n) = 2*a(n-1) - a(n-2) for n>3.
--   This file formalizes the second one, the recurrence, for every n > 3 exactly as stated.
--   (Robert Israel remarks in A195232, Nov 21 2017, that the entries of a solution differ by a
--   bounded amount, so the first differences are eventually constant; the recurrence on the full
--   range n > 3 is the claim made here.)
--
--   Formalization notes:
--   * Offset 1, as in the entry (data: 1024, 3151, 5428, 7705, 9982, ...).
--   * The lower triangle of a 4 X 4 array is made of the cells `(i, j)` with column `j ≤` row `i`
--     (`i, j ∈ {0, 1, 2, 3}`, row 0 on top, column 0 on the left), main diagonal included: its rows
--     have 1, 2, 3, 4 cells, as in the examples of the entry (10 cells in all; a(1) = 2^10). An
--     array is a map `f : Cell → Fin (n + 1)`, i.e. an entry in 0..n for each cell. Arrays are
--     labelled: they are not identified up to symmetry.
--   * The diagonal, vertical, antidiagonal and horizontal neighbors of a cell are the other cells of
--     the triangle whose row and column each differ from its own by at most 1 (the eight king
--     directions, `Adj`). "Differing by one or less" means `|f p - f q| ≤ 1`. This is the same
--     reading as in the statement of the sibling entry A195233 (row 3 of A195232).
--   * The recurrence is stated in `ℤ` for every n > 3, as in the entry.
-- source:
--   https://oeis.org/A195234

import Mathlib
import Definitions.hex_1a.hex_37.Def_Sublemma_Rem_oeis_a195234

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a195234 : ∀ n : ℕ, 3 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by sorry
end Sublemma.OEIS
