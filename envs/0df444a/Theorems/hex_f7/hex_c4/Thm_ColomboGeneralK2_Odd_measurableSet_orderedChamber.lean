-- Prove2me | Theorems.hex_f7.hex_c4.Thm_ColomboGeneralK2_Odd_measurableSet_orderedChamber
-- name    : ColomboGeneralK2.Odd.measurableSet_orderedChamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:32:27.980398+00:00
-- url     : https://prove2.me/theorems/f7c41142-cd37-42b7-9370-d3458a6be4b3
-- title:
--   Odd: measurable Set ordered Chamber
-- statement:
--   The strict ordered chamber is measurable.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L85-L102
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L85-L102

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

theorem ColomboGeneralK2.Odd.measurableSet_orderedChamber (m : Nat) :
    MeasurableSet (orderedChamber m) := by sorry
