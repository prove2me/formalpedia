-- Prove2me | Theorems.hex_f0.hex_1a.Thm_TunnellMap_Examples41_fibres_41_two_distinct
-- name    : TunnellMap.Examples41.fibres_41_two_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:46:05.351135+00:00
-- url     : https://prove2.me/theorems/f01a3a39-d098-5c5c-a50c-c36980dbc87f
-- title:
--   Examples41: fibres 41 two distinct
-- statement:
--   Both fibres really have two distinct elements.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L111-L113
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L111-L113

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.fibres_41_two_distinct :
    sourceDirect41a ≠ sourceDirect41b ∧ sourceResidual41a ≠ sourceResidual41b := by sorry
