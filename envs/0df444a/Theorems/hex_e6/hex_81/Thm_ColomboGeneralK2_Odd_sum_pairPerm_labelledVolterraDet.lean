-- Prove2me | Theorems.hex_e6.hex_81.Thm_ColomboGeneralK2_Odd_sum_pairPerm_labelledVolterraDet
-- name    : ColomboGeneralK2.Odd.sum_pairPerm_labelledVolterraDet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:19:06.90885+00:00
-- url     : https://prove2.me/theorems/e6812183-ce3a-4656-96e7-2bfd01b4ead7
-- title:
--   Odd: sum pair Perm labelled Volterra Det
-- statement:
--   Both label antisymmetrizations, performed independently.  This is the
--   pointwise algebra behind the ordered Volterra integrand.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L747-L792
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L747-L792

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

theorem ColomboGeneralK2.Odd.sum_pairPerm_labelledVolterraDet {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u a b : Fin m → Real) :
    (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        labelledVolterraDet q x s u (g.1 • a) (g.2 • b)) =
      splitDet q x a b * leftStepDet a s * rightStepDet u b := by sorry
