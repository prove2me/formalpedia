-- Prove2me | Theorems.hex_f9.hex_c3.Thm_TreeCoverHarmonicSharp_harmonic_cols_in_bounds
-- name    : TreeCoverHarmonicSharp.harmonic_cols_in_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:01:45.874973+00:00
-- url     : https://prove2.me/theorems/f9c3d2fd-f672-546c-932a-966efba80777
-- title:
--   Harmonic cols in bounds: For every `L ≥ 1`, block index `j ∈ [1, L]`, element index `i < L / j`, and offset `off < j`,
-- statement:
--   For every `L ≥ 1`, block index `j ∈ [1, L]`, element index `i < L / j`, and offset `off < j`,
--       the assigned column `i * j + off` lies strictly below `L`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TreeCoverHarmonicSharp.harmonic_cols_in_bounds` from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L177-L188

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.harmonic_cols_in_bounds (L j i off : Nat)
    (_hj : 1 ≤ j) (hi : i < L / j) (hoff : off < j) :
    i * j + off < L := by sorry
