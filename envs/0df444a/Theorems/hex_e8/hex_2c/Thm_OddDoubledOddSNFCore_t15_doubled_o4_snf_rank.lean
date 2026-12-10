-- Prove2me | Theorems.hex_e8.hex_2c.Thm_OddDoubledOddSNFCore_t15_doubled_o4_snf_rank
-- name    : OddDoubledOddSNFCore.t15_doubled_o4_snf_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:19:22.953873+00:00
-- url     : https://prove2.me/theorems/e82cfce3-79e5-52d6-90f4-39aefc1631ff
-- title:
--   T15 doubled o4 snf rank (ARR-2026-0DM1SKJ51B8KM9CJ)
-- statement:
--   Formalized theorem `OddDoubledOddSNFCore.t15_doubled_o4_snf_rank` from **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/OddDoubledOddSNFCore.lean` (`ARR-2026-0DM1SKJ51B8KM9CJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean#L92-L94

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem OddDoubledOddSNFCore.t15_doubled_o4_snf_rank :
    2 + 5 + 1 + 62 = doubledVertexCount 4 ∧
    40 + 14 + 2 + 8 + 4 + 1 + 1 = doubledVertexCount 4 := by sorry
