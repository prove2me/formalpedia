-- Prove2me | Theorems.hex_e5.hex_8a.Thm_ColomboGeneralK2_Odd_factorial_mul_recursivePf_eq_integral_selectedPairDet
-- name    : ColomboGeneralK2.Odd.factorial_mul_recursivePf_eq_integral_selectedPairDet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:55.867847+00:00
-- url     : https://prove2.me/theorems/e58a0d49-de25-4017-a73e-e130a751eadc
-- title:
--   Odd: factorial mul recursive Pf eq integral selected Pair Det
-- statement:
--   Factorial form of the arbitrary-size labelled full-domain de Bruijn
--   identity.  Keeping the factorial on the Pfaffian side makes the recursive
--   proof and its normalization explicit.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L238-L263
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L238-L263

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.factorial_mul_recursivePf_eq_integral_selectedPairDet [SigmaFinite mu] : ∀ {m : Nat}
    (Z : X → Fin (2 * m) → Fin 2 → Real), PairIntegrable mu Z →
      (Nat.factorial m : Real) *
          recursivePf m (fun i j ↦ ∫ x, pairWedge Z x i j ∂mu) =
        ∫ t : Fin m → X, selectedPairDet Z (List.Vector.ofFn t)
          ∂(Measure.pi fun _ : Fin m ↦ mu) := by sorry
