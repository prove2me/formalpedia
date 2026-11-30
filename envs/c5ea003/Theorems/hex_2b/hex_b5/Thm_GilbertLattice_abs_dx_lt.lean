-- Prove2me | Theorems.hex_2b.hex_b5.Thm_GilbertLattice_abs_dx_lt
-- name    : GilbertLattice.abs_dx_lt
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T19:24:02.212061+00:00
-- url     : https://prove2.me/theorems/2bb58132-7820-4732-903c-5c5855ad9c9e
-- title:
--   Abs dx lt
-- statement:
--   Formal statement of `GilbertLattice.abs_dx_lt` from the Aether Catalog (Shared). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem GilbertLattice.abs_dx_lt{R : ℝ} {C : Config} {c c' : ℤ × ℤ} (h : (gilbert R C).Adj c c') :
--       |px C c - px C c'| < R := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/GilbertLatticeBasic.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/GilbertLatticeBasic.lean#L88

-- Thm stub generated from Shared/GilbertLatticeBasic.lean
import Mathlib
import Definitions.hex_b7.hex_30.Def_Shared_GilbertLatticeBasic_v2

/-!
# Gilbert's disc model conditioned on the square lattice: the model

This file sets up the deterministic skeleton of the percolation model studied in
*Gilbert's disc model conditioned on the square lattice*.

One point is placed in each cell of the grid `ℤ²` (in the random model the point is
uniform in its cell; all the results formalised here are statements about *all*
admissible placements, hence they hold for every realisation of the random model).
Two points are joined by an edge when their Euclidean distance is smaller than a fixed
radius `R`.

* `GilbertLattice.Config` — a placement of one point per cell, encoded by its offset
  in the closed unit square `[0,1]²`.
* `GilbertLattice.px`, `GilbertLattice.py` — the coordinates of the point of a cell.
* `GilbertLattice.gilbert` — the resulting graph on the set of cells `ℤ × ℤ`.

The elementary facts proved here: an edge forces both coordinate differences to be
`< R`, an edge forces `0 < R`, for `R ≤ 1` neighbouring cells differ by at most one in
each coordinate, and the model is monotone in `R`.
-/

open GilbertLattice

theorem GilbertLattice.abs_dx_lt{R : ℝ} {C : Config} {c c' : ℤ × ℤ} (h : (gilbert R C).Adj c c') :
    |px C c - px C c'| < R := by sorry
