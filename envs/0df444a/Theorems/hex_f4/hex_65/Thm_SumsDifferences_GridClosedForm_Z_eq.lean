-- Prove2me | Theorems.hex_f4.hex_65.Thm_SumsDifferences_GridClosedForm_Z_eq
-- name    : SumsDifferences.GridClosedForm.Z_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:24:47.575998+00:00
-- url     : https://prove2.me/theorems/f4659ed5-503a-415b-ad23-87e0f226dedb
-- title:
--   Grid Closed Form: Z eq
-- statement:
--   The Grid Closed Form construction uses the Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L91-L94
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L91-L94

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm

theorem SumsDifferences.GridClosedForm.Z_eq (k : ℕ) : Z k = 1 - k * B 0 k := by sorry
