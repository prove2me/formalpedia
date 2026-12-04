-- Prove2me | Theorems.hex_e1.hex_45.Thm_Formalism_MainNotions_UnusedSlot80_lev0MprL_of
-- name    : Formalism.MainNotions.UnusedSlot80.lev0MprL_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:18.597809+00:00
-- url     : https://prove2.me/theorems/e1450264-02f1-54df-a3fe-a90b89c97f01
-- title:
--   Unused Slot80: lev0 Mpr L of
-- statement:
--   The Unused Slot80 construction uses the lev0 Mpr L of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L522-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L522-L532

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.lev0MprL_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h : AdmArcA D HW F Cm)
    (hMC : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
      haveI := neZero_finrank_max_unramified K
      Formalism.MainNotions.N.Pv.LocalLengthBound.MemCrit ((HW l).W K 1 LL hG)) : LevelZeroModPRefinedLocal D HW := by sorry
