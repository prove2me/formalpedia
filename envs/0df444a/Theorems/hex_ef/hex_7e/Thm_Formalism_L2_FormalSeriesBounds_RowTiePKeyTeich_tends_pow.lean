-- Prove2me | Theorems.hex_ef.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyTeich_tends_pow
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.tends_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:39.348912+00:00
-- url     : https://prove2.me/theorems/ef7e7cf3-5318-5941-9ec6-bb25cbdddb7c
-- title:
--   Row Tie PKey Teich: tends pow
-- statement:
--   The Row Tie PKey Teich construction uses the tends pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean#L60-L71

import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
open RowTiePKey RowTiePE0
variable {C : Type} [Field C] {V : VF C} {n : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.tends_pow {s : ℕ → Matrix (Fin n) (Fin n) C} {x : Matrix (Fin n) (Fin n) C}
    (hs : ∀ i j, Tends V (fun k => s k i j) (x i j)) (m : ℕ) (i j : Fin n) :
    Tends V (fun k => (s k ^ m) i j) ((x ^ m) i j) := by sorry
