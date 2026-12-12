-- Prove2me | Theorems.hex_e3.hex_9e.Thm_TreeCoverHarmonicSharp_bgrid_sharp_sq_bound
-- name    : TreeCoverHarmonicSharp.bgrid_sharp_sq_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:02:32.430682+00:00
-- url     : https://prove2.me/theorems/e39e083b-2520-5442-b5b7-4f33ad87cd0c
-- title:
--   Bgrid sharp sq bound (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.bgrid_sharp_sq_bound` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L631-L663

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.bgrid_sharp_sq_bound (m s : Nat) (hs : 1 ≤ s)
    (hmin : ((s - 1) / 2) * (s / 2) < m) :
    (s - 1) * (s - 1) + 3 ≤ 4 * m := by sorry
