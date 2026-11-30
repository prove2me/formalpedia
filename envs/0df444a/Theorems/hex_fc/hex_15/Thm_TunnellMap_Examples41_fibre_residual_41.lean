-- Prove2me | Theorems.hex_fc.hex_15.Thm_TunnellMap_Examples41_fibre_residual_41
-- name    : TunnellMap.Examples41.fibre_residual_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:56:19.020125+00:00
-- url     : https://prove2.me/theorems/fc15629b-2869-5929-9941-c9d72d3cba32
-- title:
--   Examples41: fibre residual 41
-- statement:
--   **The complete residual fibre.**
--   `paperTunnellMapExec₄₁⁻¹(4,-3,0) = {(4,-3,0), (-2,-5,1)}`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L87-L94
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L87-L94

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.fibre_residual_41 (p : BRep 41) :
    paperTunnellMapExec pos41 squarefree41 t1 p = targetResidual41 ↔
      p = sourceResidual41a ∨ p = sourceResidual41b := by sorry
