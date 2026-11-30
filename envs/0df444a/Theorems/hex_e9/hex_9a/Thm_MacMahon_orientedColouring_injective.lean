-- Prove2me | Theorems.hex_e9.hex_9a.Thm_MacMahon_orientedColouring_injective
-- name    : MacMahon.orientedColouring_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:44:50.790118+00:00
-- url     : https://prove2.me/theorems/e99a10f6-e1eb-55fb-aaf4-a5d92b597694
-- title:
--   Mac Mahon: oriented Colouring injective
-- statement:
--   The Mac Mahon construction uses the oriented Colouring injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L29-L45
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L29-L45

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.orientedColouring_injective : Function.Injective orientedColouring := by sorry
