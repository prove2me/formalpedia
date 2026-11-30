-- Prove2me | Theorems.hex_db.hex_96.Thm_TunnellMap_Examples41_recordListEqExec_iff
-- name    : TunnellMap.Examples41.recordListEqExec_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:56:52.620839+00:00
-- url     : https://prove2.me/theorems/db960f5e-ead0-5452-98fa-0d0dde3f8ca0
-- title:
--   Examples41: record List Eq Exec iff
-- statement:
--   The Examples41 construction uses the record List Eq Exec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L79-L86
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L79-L86

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.recordListEqExec_iff :
    ∀ l m : List IncidentRecord, recordListEqExec l m = true ↔ l = m
  := by sorry
