-- Prove2me | Theorems.hex_ff.hex_26.Thm_ColomboGeneralK2_Odd_labelledVolterraDet_prod_integrable
-- name    : ColomboGeneralK2.Odd.labelledVolterraDet_prod_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:42.390139+00:00
-- url     : https://prove2.me/theorems/ff261102-3741-4e8c-a515-95350673b335
-- title:
--   Odd: labelled Volterra Det prod integrable
-- statement:
--   The Odd construction uses the labelled Volterra Det prod integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L802-L820
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L802-L820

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

theorem ColomboGeneralK2.Odd.labelledVolterraDet_prod_integrable {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    Integrable
      (fun z : (Fin m → Real) × (Fin m → Real) ↦
        labelledVolterraDet q x s u z.1 z.2)
      ((tupleVolume m).prod (tupleVolume m)) := by sorry
