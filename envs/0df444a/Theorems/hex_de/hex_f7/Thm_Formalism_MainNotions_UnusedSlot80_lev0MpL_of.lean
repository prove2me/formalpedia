-- Prove2me | Theorems.hex_de.hex_f7.Thm_Formalism_MainNotions_UnusedSlot80_lev0MpL_of
-- name    : Formalism.MainNotions.UnusedSlot80.lev0MpL_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:22:31.561313+00:00
-- url     : https://prove2.me/theorems/def7c774-fa42-5153-ab3b-d4151e4b10c4
-- title:
--   Unused Slot80: lev0 Mp L of
-- statement:
--   The Unused Slot80 construction uses the lev0 Mp L of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPrimOfGood.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPrimOfGood.lean#L67-L73

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelZeroMembershipOfHorizontal
import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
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

theorem Formalism.MainNotions.UnusedSlot80.lev0MpL_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hAdm : AdmArcA D HW F Cm) (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : LevelZeroModPLocal D HW := by sorry
