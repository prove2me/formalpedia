-- Prove2me | Theorems.hex_f5.hex_14.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_pow
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.Cg.pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:50.636875+00:00
-- url     : https://prove2.me/theorems/f514ac0e-51fe-5dea-b24f-3ff40e485840
-- title:
--   Cg: pow
-- statement:
--   The Cg construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L98-L106

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.IndAr.Cg.pow {δ : ℝ} {x x' : C} (hx : V.Ge 0 x) (hx' : V.Ge 0 x') (h : Cg V δ x x') (n : ℕ) :
    Cg V δ (x ^ n) (x' ^ n) := by sorry
