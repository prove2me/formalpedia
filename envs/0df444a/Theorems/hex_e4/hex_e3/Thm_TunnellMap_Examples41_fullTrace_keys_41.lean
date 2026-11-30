-- Prove2me | Theorems.hex_e4.hex_e3.Thm_TunnellMap_Examples41_fullTrace_keys_41
-- name    : TunnellMap.Examples41.fullTrace_keys_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:41:56.788452+00:00
-- url     : https://prove2.me/theorems/e4e31e9f-fc65-5c19-902b-8266191374ec
-- title:
--   Examples41: full Trace keys 41
-- statement:
--   The keys of the four generated rows, named by the manuscript's
--   representative edge keys.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L117-L135
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L117-L135

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.fullTrace_keys_41 :
    (fullTrace s1 (framesExec squarefree41 s1)).map IncidentRecord.key =
        [representativeEdgeKey s1 t1, representativeEdgeKey s1 t3,
         representativeEdgeKey s1 t2, representativeEdgeKey s1 t4] ∧
      (fullTrace s2 (framesExec squarefree41 s2)).map IncidentRecord.key =
        [representativeEdgeKey s2 t1, representativeEdgeKey s2 t4,
         representativeEdgeKey s2 t2, representativeEdgeKey s2 t3] ∧
      (fullTrace s3 (framesExec squarefree41 s3)).map IncidentRecord.key =
        [representativeEdgeKey s3 t4, representativeEdgeKey s3 t2,
         representativeEdgeKey s3 t3, representativeEdgeKey s3 t1] ∧
      (fullTrace s4 (framesExec squarefree41 s4)).map IncidentRecord.key =
        [representativeEdgeKey s4 t3, representativeEdgeKey s4 t2,
         representativeEdgeKey s4 t4, representativeEdgeKey s4 t1] := by sorry
