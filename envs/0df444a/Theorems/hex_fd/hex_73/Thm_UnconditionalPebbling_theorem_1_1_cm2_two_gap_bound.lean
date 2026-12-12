-- Prove2me | Theorems.hex_fd.hex_73.Thm_UnconditionalPebbling_theorem_1_1_cm2_two_gap_bound
-- name    : UnconditionalPebbling.theorem_1_1_cm2_two_gap_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:39.530907+00:00
-- url     : https://prove2.me/theorems/fd73ccc3-1ec7-552a-a834-e50070185c83
-- title:
--   Theorem 1 1 cm2 two gap bound: **Theorem 1.1(b) (`C_m^2` Cyclic 2-Gap Cluster Inequality — Full Generality for ALL `m ≥ 4`):**
-- statement:
--   **Theorem 1.1(b) (`C_m^2` Cyclic 2-Gap Cluster Inequality — Full Generality for ALL `m ≥ 4`):**
--       If a Boolean occupancy mask `S` on `{0, ..., m - 1}` has `r` indices where both `i` and `(i+1)%m`
--       are empty (i.e. `r` starts of ≥2-empty gaps, separating `r` clusters in `C_m^2`),
--       then `|S| + 2 * r ≤ m`!
--       Formulated cleanly via disjointness of `S` and `{start_k, (start_k + 1) % m}` for `r` starts
--       with `start_k` strictly spaced by `≥ 2` (since a `≥ 2`-gap ends at an occupied vertex before the next gap starts)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.theorem_1_1_cm2_two_gap_bound` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L707-L791

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.theorem_1_1_cm2_two_gap_bound (m : Nat) (occ gapStart : Nat → Bool)
    (hdisj0 : ∀ i, i < m → gapStart i = true → occ i = false)
    (hdisj1 : ∀ i, i < m → gapStart i = true → occ ((i + 1) % m) = false)
    (hsep : ∀ i, i < m → gapStart i = true → gapStart ((i + 1) % m) = false) :
    natSum m (fun i => if occ i then 1 else 0) +
      2 * natSum m (fun i => if gapStart i then 1 else 0) ≤ m := by sorry
