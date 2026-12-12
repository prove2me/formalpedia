-- Prove2me | Theorems.hex_f8.hex_79.Thm_UnconditionalPebbling_theorem_1_2_path_phi0_step
-- name    : UnconditionalPebbling.theorem_1_2_path_phi0_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:20.973018+00:00
-- url     : https://prove2.me/theorems/f8797611-8b6d-569e-b6e8-7c56f98e6b07
-- title:
--   Theorem 1 2 path phi0 step (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.theorem_1_2_path_phi0_step` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1355-L1376

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.theorem_1_2_path_phi0_step {k : Nat} {c c' : Config}
    (hs : PebStep (pathGraph k) c c') :
    (hs.v + 1 = hs.u ∧ phi0Scaled k c' = phi0Scaled k c) ∨
    (hs.u + 1 = hs.v ∧ phi0Scaled k c' + 3 * 2 ^ (k - 1 - hs.v) = phi0Scaled k c) := by sorry
