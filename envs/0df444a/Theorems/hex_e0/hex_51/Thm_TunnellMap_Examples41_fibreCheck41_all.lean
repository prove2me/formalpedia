-- Prove2me | Theorems.hex_e0.hex_51.Thm_TunnellMap_Examples41_fibreCheck41_all
-- name    : TunnellMap.Examples41.fibreCheck41_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:01:06.621206+00:00
-- url     : https://prove2.me/theorems/e051f3c4-61a5-4597-ad4f-34cf78af2364
-- title:
--   Examples41: fibre Check41 all
-- statement:
--   **The exhaustive check.**  Over the complete enumeration of the 32
--   representations of `41`, the two displayed fibres are exactly the displayed
--   pairs.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L68-L69
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L68-L69

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.fibreCheck41_all : (bRepList 41).all fibreCheck41 = true := by sorry
