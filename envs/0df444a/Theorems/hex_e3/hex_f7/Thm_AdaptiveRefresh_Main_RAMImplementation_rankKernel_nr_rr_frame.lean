-- Prove2me | Theorems.hex_e3.hex_f7.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_nr_rr_frame
-- name    : AdaptiveRefresh.Main.RAMImplementation.rankKernel_nr_rr_frame
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:22:49.854375+00:00
-- url     : https://prove2.me/theorems/e3f78056-8a9a-549f-b915-1b791fa06ded
-- title:
--   rankKernel_nr_rr_frame
-- statement:
--   Rank selection preserves the caller's registers outside its scratch range and preserves both memory arrays.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.rankKernel_nr_rr_frame (k : ℕ) (s : ArithmeticState) :
    (∀ r, r < 61 ∨ 67 ≤ r → ((arithmeticStep rankKernel)^[k] s).nr r = s.nr r) ∧
    (∀ r, r ≠ 61 → r ≠ 62 → ((arithmeticStep rankKernel)^[k] s).rr r = s.rr r) ∧
    ((arithmeticStep rankKernel)^[k] s).nm = s.nm ∧
    ((arithmeticStep rankKernel)^[k] s).rm = s.rm := by sorry
