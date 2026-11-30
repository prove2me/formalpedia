-- Prove2me | Theorems.hex_dd.hex_82.Thm_ColomboGeneralK2_Odd_coordinateDifference_apply
-- name    : ColomboGeneralK2.Odd.coordinateDifference_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:32:26.872329+00:00
-- url     : https://prove2.me/theorems/dd82bda5-d25d-4be3-9217-3980e37f305b
-- title:
--   Odd: coordinate Difference apply
-- statement:
--   The Odd construction uses the coordinate Difference apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L158-L161
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L158-L161

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.coordinateDifference_apply {m : Nat} (i j : Fin m)
    (t : Fin m → Real) :
    coordinateDifference i j t = t i - t j := by sorry
