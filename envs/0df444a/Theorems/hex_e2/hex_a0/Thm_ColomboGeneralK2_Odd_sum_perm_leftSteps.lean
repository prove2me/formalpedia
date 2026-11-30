-- Prove2me | Theorems.hex_e2.hex_a0.Thm_ColomboGeneralK2_Odd_sum_perm_leftSteps
-- name    : ColomboGeneralK2.Odd.sum_perm_leftSteps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:29.365415+00:00
-- url     : https://prove2.me/theorems/e2a0d9ae-579f-5fb0-a22d-a6833bf6ba99
-- title:
--   Odd: sum perm left Steps
-- statement:
--   The left chamber sum is the left step determinant, not a factorial
--   multiple of it.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L698-L719
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L698-L719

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

theorem ColomboGeneralK2.Odd.sum_perm_leftSteps {m : Nat} (a s : Fin m → Real) :
    (∑ σ : Equiv.Perm (Fin m),
        ((σ.sign : Int) : Real) *
          ∏ j, strictStep ((σ • a) j) (s j)) =
      leftStepDet a s := by sorry
