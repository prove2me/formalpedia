-- Prove2me | Theorems.hex_f8.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_lev0MpL_of_from
-- name    : Formalism.MainNotions.UnusedSlot80.lev0MpL_of_from
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:22:35.674977+00:00
-- url     : https://prove2.me/theorems/f8634fe1-4c40-5e73-8c20-8eb8d23a6610
-- title:
--   Unused Slot80: lev0 Mp L of from
-- statement:
--   The Unused Slot80 construction uses the lev0 Mp L of from property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPrimOfGood.lean#L50-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPrimOfGood.lean#L50-L65

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelZeroMembershipOfHorizontal
import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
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
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.lev0MpL_of_from (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hAdm : AdmArcA D HW F Cm) (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hW : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
      haveI := neZero_finrank_max_unramified K
      Crit0.LevelMapsCompatible ((HW l).W K 1 LL hG) ((Cm l).C K 1 LL hG).tie.levB) :
    LevelZeroModPLocal D HW := by sorry
