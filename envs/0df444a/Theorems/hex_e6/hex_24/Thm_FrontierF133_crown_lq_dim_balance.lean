-- Prove2me | Theorems.hex_e6.hex_24.Thm_FrontierF133_crown_lq_dim_balance
-- name    : FrontierF133.crown_lq_dim_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:25:28.521665+00:00
-- url     : https://prove2.me/theorems/e62410eb-1b3b-5790-a280-44f40bbc48f6
-- title:
--   Crown lq dim balance: 4. Crown L/Q dimension balance for n >= 3: n + 1 + (n - 3) + 2 = 2*n
-- statement:
--   4. Crown L/Q dimension balance for n >= 3: n + 1 + (n - 3) + 2 = 2*n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.crown_lq_dim_balance` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L85-L86

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.crown_lq_dim_balance (n : Nat) (hn : 3 ≤ n) :
    n + 1 + (n - 3) + 2 = 2 * n := by sorry
