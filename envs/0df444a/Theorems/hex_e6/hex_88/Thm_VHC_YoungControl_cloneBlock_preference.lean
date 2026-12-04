-- Prove2me | Theorems.hex_e6.hex_88.Thm_VHC_YoungControl_cloneBlock_preference
-- name    : VHC.YoungControl.cloneBlock_preference
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:17:52.211051+00:00
-- url     : https://prove2.me/theorems/e688d703-affc-527d-bb2e-17684222391f
-- title:
--   Each clone beats its cyclic predecessor on a unique rotation
-- statement:
--   For a block with N ≥ 2 clones, clone j beats its cyclic predecessor within the block on exactly the ballot of serial number j, among the N possible serial numbers.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.cloneBlock_preference {N s c j : ℕ} (hN : 2 ≤ N) (hs : s < N) (hc : 2 ≤ c) (hj : j < N) :
    let id := fun i : ℕ => 2+(c-2)*N+i
    let prev := if j=0 then N-1 else j-1
    Prefers (cloneBlock N s c) (id j) (id prev) ↔ s=j := by sorry
