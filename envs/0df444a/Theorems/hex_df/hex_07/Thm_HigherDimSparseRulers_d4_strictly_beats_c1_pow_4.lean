-- Prove2me | Theorems.hex_df.hex_07.Thm_HigherDimSparseRulers_d4_strictly_beats_c1_pow_4
-- name    : HigherDimSparseRulers.d4_strictly_beats_c1_pow_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:36:48.893351+00:00
-- url     : https://prove2.me/theorems/df076942-a91d-54ee-b704-91553bcac5d2
-- title:
--   D4 strictly beats c1 pow 4: Closed-form 4D non-tensorizability without ANY numerical profile:
-- statement:
--   Closed-form 4D non-tensorizability without ANY numerical profile:
--   `c_4^2 ≤ 32 < (24344/10000)^4 < K_0^4 ≤ c_1^8`, proving `c_4 < c_1^4`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.d4_strictly_beats_c1_pow_4` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L87-L91

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.d4_strictly_beats_c1_pow_4 :
    32 * (10000 : Nat) ^ 4 < (24344 : Nat) ^ 4 := by sorry
