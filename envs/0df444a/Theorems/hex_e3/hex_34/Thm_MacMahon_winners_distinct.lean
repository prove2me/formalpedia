-- Prove2me | Theorems.hex_e3.hex_34.Thm_MacMahon_winners_distinct
-- name    : MacMahon.winners_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:39:05.069302+00:00
-- url     : https://prove2.me/theorems/e3340852-b79c-5e0f-851e-59c693f5aa49
-- title:
--   Mac Mahon: winners distinct
-- statement:
--   The Mac Mahon construction uses the winners distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L44-L44
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L44-L44

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.winners_distinct : Function.Injective winner := by sorry
