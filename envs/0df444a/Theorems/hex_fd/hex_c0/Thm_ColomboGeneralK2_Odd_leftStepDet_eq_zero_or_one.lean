-- Prove2me | Theorems.hex_fd.hex_c0.Thm_ColomboGeneralK2_Odd_leftStepDet_eq_zero_or_one
-- name    : ColomboGeneralK2.Odd.leftStepDet_eq_zero_or_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:22.144421+00:00
-- url     : https://prove2.me/theorems/fdc0652a-745d-5c45-8e5f-b52af5f46528
-- title:
--   Odd: left Step Det eq zero or one
-- statement:
--   On strictly ordered lists, the left step determinant is exactly `0` or
--   `1`; in particular it is nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L287-L292
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L287-L292

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.leftStepDet_eq_zero_or_one {m : Nat} {a s : Fin m → Real}
    (ha : StrictMono a) (hs : StrictMono s) :
    leftStepDet a s = 0 ∨ leftStepDet a s = 1 := by sorry
