-- Prove2me | Theorems.hex_e8.hex_78.Thm_DensityHalesJewett_Subspace_composeLine_idxFun
-- name    : DensityHalesJewett.Subspace.composeLine_idxFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:19.779347+00:00
-- url     : https://prove2.me/theorems/e878f952-c64f-53e7-add8-2e678cca7585
-- title:
--   Subspace: compose Line idx Fun
-- statement:
--   The Subspace construction uses the compose Line idx Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L68-L70
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L68-L70

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {α η θ ι : Type*}

theorem DensityHalesJewett.Subspace.composeLine_idxFun (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun := by sorry
