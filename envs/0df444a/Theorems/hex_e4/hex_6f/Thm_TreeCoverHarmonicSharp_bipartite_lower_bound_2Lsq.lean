-- Prove2me | Theorems.hex_e4.hex_6f.Thm_TreeCoverHarmonicSharp_bipartite_lower_bound_2Lsq
-- name    : TreeCoverHarmonicSharp.bipartite_lower_bound_2Lsq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:03:25.472707+00:00
-- url     : https://prove2.me/theorems/e46f8142-409c-5035-8e41-c0cbc43452e4
-- title:
--   Bipartite lower bound 2 Lsq (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.bipartite_lower_bound_2Lsq` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L159-L173

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.bipartite_lower_bound_2Lsq (m L : Nat) (hm : 1 ≤ m) (d : Nat → Nat)
    (hcov : ∀ j, j < m → j + 1 ≤ L * d j)
    (hbud : sumUpTo d m ≤ L * m) :
    m + 1 ≤ 2 * L * L := by sorry
