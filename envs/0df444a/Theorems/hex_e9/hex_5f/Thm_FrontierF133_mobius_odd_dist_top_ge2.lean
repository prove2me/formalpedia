-- Prove2me | Theorems.hex_e9.hex_5f.Thm_FrontierF133_mobius_odd_dist_top_ge2
-- name    : FrontierF133.mobius_odd_dist_top_ge2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:25:42.977922+00:00
-- url     : https://prove2.me/theorems/e95f78d0-1b80-5a05-a14f-b9fa52b2a836
-- title:
--   Mobius odd dist top ge2: 9. Mobius odd-distance core top invariant divisor bound: (n + 1)^2 - 2 >= 2 for n >= 1
-- statement:
--   9. Mobius odd-distance core top invariant divisor bound: (n + 1)^2 - 2 >= 2 for n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.mobius_odd_dist_top_ge2` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L133-L136

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.mobius_odd_dist_top_ge2 (n : Nat) (hn : 1 ≤ n) :
    2 ≤ (n + 1) * (n + 1) - 2 := by sorry
