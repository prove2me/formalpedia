-- Prove2me | Theorems.hex_e2.hex_95.Thm_ColomboGeneralK2_Odd_rightStepDet_support
-- name    : ColomboGeneralK2.Odd.rightStepDet_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:00.633131+00:00
-- url     : https://prove2.me/theorems/e295ebb4-0486-5687-b382-e0793446699d
-- title:
--   Odd: right Step Det support
-- statement:
--   Nonzero right step determinant support forces `u_i<b_i`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L321-L325
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L321-L325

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

theorem ColomboGeneralK2.Odd.rightStepDet_support {m : Nat} {u b : Fin m → Real}
    (hu : StrictMono u) (hb : StrictMono b) (hdet : rightStepDet u b ≠ 0) :
    ∀ i, u i < b i := by sorry
