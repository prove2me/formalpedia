-- Prove2me | Theorems.hex_f9.hex_58.Thm_QuditBH_bell_nuclear_norm_exact
-- name    : QuditBH.bell_nuclear_norm_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:36.925501+00:00
-- url     : https://prove2.me/theorems/f95840ed-3864-5259-8882-67ede3004511
-- title:
--   Bell nuclear norm exact: Universal 2-qubit Bell-eigenvalue supremum identity over `Int` (and hence `Q` and `R`):
-- statement:
--   Universal 2-qubit Bell-eigenvalue supremum identity over `Int` (and hence `Q` and `R`):
--       for ANY `s1, s2, s3`, the maximum absolute value of the four Bell eigenvalues
--       `{s1 - s2 + s3, -s1 + s2 + s3, s1 + s2 - s3, -s1 - s2 - s3}`
--       equals the nuclear norm `|s1| + |s2| + |s3|` identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.bell_nuclear_norm_exact` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L462-L471

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.bell_nuclear_norm_exact (s1 s2 s3 : Int) :
    max (max (iabs (s1 - s2 + s3)) (iabs (-s1 + s2 + s3)))
        (max (iabs (s1 + s2 - s3)) (iabs (-s1 - s2 - s3))) =
    iabs s1 + iabs s2 + iabs s3 := by sorry
