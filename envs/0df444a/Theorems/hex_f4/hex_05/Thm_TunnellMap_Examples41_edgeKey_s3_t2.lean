-- Prove2me | Theorems.hex_f4.hex_05.Thm_TunnellMap_Examples41_edgeKey_s3_t2
-- name    : TunnellMap.Examples41.edgeKey_s3_t2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:27:39.370805+00:00
-- url     : https://prove2.me/theorems/f4054322-7b51-4399-8a0a-f461fefd034b
-- title:
--   Examples41: edge Key s3 t2
-- statement:
--   The Examples41 construction uses the edge Key s3 t2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Residual.lean#L336-L343
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Residual.lean#L336-L343

import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
import Definitions.hex_bc.hex_39.Def_TunnellMap_Examples41Residual
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000

theorem TunnellMap.Examples41.edgeKey_s3_t2 : representativeEdgeKey s3 t2 = key41 5 1 1 (-1) := by sorry
