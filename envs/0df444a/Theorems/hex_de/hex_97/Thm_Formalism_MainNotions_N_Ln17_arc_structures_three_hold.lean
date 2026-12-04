-- Prove2me | Theorems.hex_de.hex_97.Thm_Formalism_MainNotions_N_Ln17_arc_structures_three_hold
-- name    : Formalism.MainNotions.N.Ln17.arc_structures_three_hold
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:25.73186+00:00
-- url     : https://prove2.me/theorems/de97654a-edac-5d84-82e0-dd59ad75f34e
-- title:
--   Ln17: arc structures three hold
-- statement:
--   The Ln17 construction uses the arc structures three hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcStructuresThreeHold.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcStructuresThreeHold.lean#L19-L30

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_42.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinrankEqOneOfBijectiveBis
import Definitions.hex_ba.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulPowDifferenceIdentity
import Definitions.hex_5f.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LetterWindowBoundedBelow
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)

theorem Formalism.MainNotions.N.Ln17.arc_structures_three_hold {CR CA CB CK : ℝ} (hU : AdmBoundsB D HW F Cm CR CA CB CK)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) (hK : CaseA K LL) :
    Formalism.MainNotions.N.FrobeniusPowerSeries.ArcSecMapCore ((HW l).W K 1 LL hG) ∧
      Formalism.MainNotions.N.FrobeniusPowerSeries.HorFrameCore ((HW l).W K 1 LL hG) ∧ Formalism.MainNotions.N.FrobeniusPowerSeries.ArcFilLowCore ((HW l).W K 1 LL hG) := by sorry
