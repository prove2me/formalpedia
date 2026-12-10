-- Prove2me | Theorems.hex_fd.hex_50.Thm_LatinSquareMOLSSNFCore_t04_net_rank_nullity
-- name    : LatinSquareMOLSSNFCore.t04_net_rank_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:08:44.569162+00:00
-- url     : https://prove2.me/theorems/fd500e55-d12f-5e09-8b55-38a1a0e05b52
-- title:
--   T04 net rank nullity (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t04_net_rank_nullity` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L60-L63

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t04_net_rank_nullity (n : Nat) (hn : 1 ≤ n) :
    netRank n + 2 = netCols n := by sorry
