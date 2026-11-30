-- Prove2me | Theorems.hex_dd.hex_cb.Thm_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_right_smul
-- name    : Formalism.MainNotions.LemmaBAlt.sum_ite_eq_right_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:20:56.65726+00:00
-- url     : https://prove2.me/theorems/ddcbaa28-95d1-49be-8d52-e53eb687e6f7
-- title:
--   Lemma BAlt: sum ite eq right smul
-- statement:
--   The Lemma BAlt construction uses the sum ite eq right smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L640-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L640-L645

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.sum_ite_eq_right_smul {n : ℕ} {P F : Type*} [CommRing P] [AddCommGroup F] [Module P F] (y : P) (b : Fin n)
    (o : Fin n → Module.End P F) (K : F) : ∑ m, (if m = b then y else 0) • o m K = y • o b K := by sorry
