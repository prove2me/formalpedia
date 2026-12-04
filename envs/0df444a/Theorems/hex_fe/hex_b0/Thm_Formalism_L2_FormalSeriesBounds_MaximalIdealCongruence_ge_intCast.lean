-- Prove2me | Theorems.hex_fe.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_ge_intCast
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.ge_intCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:33.131021+00:00
-- url     : https://prove2.me/theorems/feb038c7-6e16-548f-9089-8e59a299a4b6
-- title:
--   Maximal Ideal Congruence: ge int Cast
-- statement:
--   The Maximal Ideal Congruence construction uses the ge int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L49-L54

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

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.ge_intCast (z : ℤ) : V.Ge 0 (z : C) := by sorry
