-- Prove2me | Theorems.hex_e4.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_eval_end
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tg_eval_end
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:38:50.155056+00:00
-- url     : https://prove2.me/theorems/e47b9f0f-6afa-5c3f-b73e-94282b542c9d
-- title:
--   Pf: tg eval end
-- statement:
--   The Pf construction uses the tg eval end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCGlue.lean#L58-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCGlue.lean#L58-L86

import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.tg_eval_end (L : LvDat C0 CE1 CE2 mu X β) (ju : ∀ j, Fin (X.seg C0 CE1 CE2 j).t → ℕ)
    (du : ∀ j, Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X) (j : Fin (numSeg X.TT)) :
    ∑ j', (tgHD L j' (ju j') (du j') (wLet X (topEnd X j, true)) + tgWM X j' A (wLet X (topEnd X j, true))) =
      L.jp j + du j (chU _) + ∑ c, A ((topEnd X j, true), c) := by sorry
