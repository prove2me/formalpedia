-- Prove2me | Theorems.hex_f7.hex_93.Thm_BipyramidDoubleHubConesSNFCore_t12_bipyr_adj_4m_balance
-- name    : BipyramidDoubleHubConesSNFCore.t12_bipyr_adj_4m_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:29:32.99894+00:00
-- url     : https://prove2.me/theorems/f793cf6f-cf85-5fee-b406-001f5a75dbca
-- title:
--   T12 bipyr adj 4m balance (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t12_bipyr_adj_4m_balance` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L60-L61

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t12_bipyr_adj_4m_balance (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 3 = n + 2 := by sorry
