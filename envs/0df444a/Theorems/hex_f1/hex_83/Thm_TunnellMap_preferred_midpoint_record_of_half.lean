-- Prove2me | Theorems.hex_f1.hex_83.Thm_TunnellMap_preferred_midpoint_record_of_half
-- name    : TunnellMap.preferred_midpoint_record_of_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:48:24.006802+00:00
-- url     : https://prove2.me/theorems/f1832482-edb8-4064-a7e5-4820c97121aa
-- title:
--   Tunnell Map: preferred midpoint record of half
-- statement:
--   The Tunnell Map construction uses the preferred midpoint record of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/MidpointRecord.lean#L45-L108
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/MidpointRecord.lean#L45-L108

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_8f.hex_c6.Def_TunnellMap_MidpointBound
import Definitions.hex_10.hex_92.Def_TunnellMap_MidpointRecord
set_option autoImplicit true
open TunnellMap

theorem TunnellMap.preferred_midpoint_record_of_half {n : ℤ} (hn : Odd n)
    (s : BResidual n) (t target : AResidual n) (htarget : target = preferredTarget s t)
    (h : Triple) (hodd : Odd h.z)
    (hhalf : IsHalfSum h (residualSourceLift s) (residualTargetLift target))
    (hpref : preferredVector s t = vsmul 2 h) :
    Nonempty (PreferredMidpointRecord s t) := by sorry
