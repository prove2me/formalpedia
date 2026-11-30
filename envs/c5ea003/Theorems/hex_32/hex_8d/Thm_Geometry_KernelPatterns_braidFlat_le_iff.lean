-- Prove2me | Theorems.hex_32.hex_8d.Thm_Geometry_KernelPatterns_braidFlat_le_iff
-- name    : Geometry.KernelPatterns.braidFlat_le_iff
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:19:15.51047+00:00
-- url     : https://prove2.me/theorems/328dea26-1bdc-4c00-804e-e1fc09a9d8d9
-- title:
--   Inclusion of flats is refinement of kernels (order-reversingly).
-- statement:
--   Inclusion of flats is refinement of kernels (order-reversingly).
--
--   ```lean
--   theorem Geometry.KernelPatterns.braidFlat_le_iff[DecidableEq X] {Y : Type*} [DecidableEq Y]
--       (x : Fin n → X) (y : Fin n → Y) :
--       braidFlat x ≤ braidFlat y ↔ ∀ i j, y i = y j → x i = x j := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/KernelPatterns/BraidFlats.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/KernelPatterns/BraidFlats.lean#L50

-- Thm stub generated from Geometry/KernelPatterns/BraidFlats.lean
import Mathlib
import Definitions.hex_72.hex_93.Def_Geometry_KernelPatterns_Bell
import Definitions.hex_c5.hex_ff.Def_Geometry_KernelPatterns_BraidFlats

/-!
# Kernel patterns as the flats of the braid arrangement

The braid arrangement `A_{n-1}` in `ℝ^n` is the family of hyperplanes
`H_{ij} = {v | v i = v j}`.  Its *flats* (the elements of its intersection
lattice) are the subspaces obtained by intersecting families of these
hyperplanes; each such subspace is cut out by the equations coming from an
equivalence relation on the index set.

This file is the geometric side of `Geometry.KernelPatterns.Core`:

* `braidFlat x` — the flat cut out by the kernel of the tuple `x`.
* `braidFlat_eq_iff` — **two tuples cut out the same flat iff they have the
  same kernel pattern**, so `pat` is a complete invariant of the flat.
* `braidFlat_le_iff` — the (order-reversing) dictionary between inclusion of
  flats and refinement of kernels.
* `finrank_braidFlat` — the dimension of the flat is the number of blocks.
* `card_braidFlats` — the intersection lattice of the braid arrangement has
  exactly `(patterns n n).card` elements; for `n ≤ 5` this is the Bell number
  (`card_braidFlats_five : ... = 52`).
-/

open Geometry.KernelPatterns

open Finset

variable {n : ℕ} {X : Type*}

theorem Geometry.KernelPatterns.braidFlat_le_iff[DecidableEq X] {Y : Type*} [DecidableEq Y]
    (x : Fin n → X) (y : Fin n → Y) :
    braidFlat x ≤ braidFlat y ↔ ∀ i j, y i = y j → x i = x j := by sorry
