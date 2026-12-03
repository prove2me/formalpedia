-- Prove2me | Theorems.hex_e5.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_of_natCast_mul
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_of_natCast_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:44:54.253596+00:00
-- url     : https://prove2.me/theorems/e56940bb-eff4-5c4a-b510-6e8a3caed5ec
-- title:
--   Maximal Ideal Congruence: mm of nat Cast mul
-- statement:
--   The Maximal Ideal Congruence construction uses the mm of nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L56-L71

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_of_natCast_mul {n : ℕ} (h : ¬ V.l ∣ n) {x : C} (hx : V.Ge 0 x) (hm : V.MM ((n : C) * x)) :
    V.MM x := by sorry
