-- Prove2me | Theorems.hex_f9.hex_0a.Thm_ColomboGeneralK2_Odd_tupleVolume_collision_zero
-- name    : ColomboGeneralK2.Odd.tupleVolume_collision_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:22.923039+00:00
-- url     : https://prove2.me/theorems/f90a5ed9-8a8d-5c5b-934d-2f49a210b42c
-- title:
--   Odd: tuple Volume collision zero
-- statement:
--   A collision hyperplane has zero finite-dimensional Lebesgue measure.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L164-L181
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L164-L181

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

theorem ColomboGeneralK2.Odd.tupleVolume_collision_zero {m : Nat} (i j : Fin m) (hij : i ≠ j) :
    tupleVolume m {t | t i = t j} = 0 := by sorry
