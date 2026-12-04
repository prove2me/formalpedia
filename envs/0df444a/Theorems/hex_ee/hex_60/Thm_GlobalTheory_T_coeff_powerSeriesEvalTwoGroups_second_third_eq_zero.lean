-- Prove2me | Theorems.hex_ee.hex_60.Thm_GlobalTheory_T_coeff_powerSeriesEvalTwoGroups_second_third_eq_zero
-- name    : GlobalTheory.T.coeff_powerSeriesEvalTwoGroups_second_third_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:40:54.969481+00:00
-- url     : https://prove2.me/theorems/ee60b416-d7d1-56aa-b801-b4b0dbff87cd
-- title:
--   T: coeff power Series Eval Two Groups second third eq zero
-- statement:
--   The T construction uses the coeff power Series Eval Two Groups second third eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_37.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZero
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_62.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_powerSeriesEvalTwoGroups_second_third_eq_zero : ∀ {R : Type} [CommRing R] {d : ℕ} (c : MvPowerSeries (Fin d ⊕ Fin d) R) (a b e : Fin d →₀ ℕ), a ≠ 0 → coeff (Finsupp.sumElim a (Finsupp.sumElim b e)) (at2 c x2 x3) = 0 := by sorry
