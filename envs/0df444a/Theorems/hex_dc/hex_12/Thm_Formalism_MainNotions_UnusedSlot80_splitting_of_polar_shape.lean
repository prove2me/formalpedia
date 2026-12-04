-- Prove2me | Theorems.hex_dc.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_splitting_of_polar_shape
-- name    : Formalism.MainNotions.UnusedSlot80.splitting_of_polar_shape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:45:08.056728+00:00
-- url     : https://prove2.me/theorems/dc1211ef-cc9b-5107-b1c6-0be4df47bd06
-- title:
--   Unused Slot80: splitting of polar shape
-- statement:
--   The Unused Slot80 construction uses the splitting of polar shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfPolarShape.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfPolarShape.lean#L10-L16

import Definitions.hex_53.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfLiteratureExactness
import Definitions.hex_49.hex_65.Def_Formalism_SharpRestriction_LevelLetterCocycles_PolarToPoleOfCtx
import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfPolarShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.UnusedSlot80.splitting_of_polar_shape (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmSplitA D HW F Cm) (hArc : AdmArcA D HW F Cm)
    (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F)
    (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (hSP : Split.SplitPolarL D HW) : SplittingArcLifting D HW F Cm := by sorry
