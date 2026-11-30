-- Prove2me | Theorems.hex_f1.hex_64.Thm_TunnellMap_Examples41_aResidualTriples_41
-- name    : TunnellMap.Examples41.aResidualTriples_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:22:25.357333+00:00
-- url     : https://prove2.me/theorems/f164eee8-e708-4fb6-b99a-b2d9345c3ebb
-- title:
--   Examples41: a Residual Triples 41
-- statement:
--   **The residual target subset:** `t1, t2, t3, t4` and their antipodes.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L91-L95
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L91-L95

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.aResidualTriples_41 :
    aResidualTriples 41 =
      [⟨-4, -3, 0⟩, ⟨-4, 3, 0⟩, ⟨0, -3, -1⟩, ⟨0, -3, 1⟩,
       ⟨0, 3, -1⟩, ⟨0, 3, 1⟩, ⟨4, -3, 0⟩, ⟨4, 3, 0⟩] := by sorry
