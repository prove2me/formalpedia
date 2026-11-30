-- Prove2me | Theorems.hex_de.hex_9c.Thm_Formalism_MainNotions_UnusedSlot80_LG_taylor_two_var
-- name    : Formalism.MainNotions.UnusedSlot80.LG.taylor_two_var
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:54:17.938147+00:00
-- url     : https://prove2.me/theorems/de9ceaad-1447-5a00-bcc1-50028817bbdb
-- title:
--   LG: taylor two var
-- statement:
--   The LG construction uses the taylor two var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L70-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L70-L99

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open MvPowerSeries

theorem Formalism.MainNotions.UnusedSlot80.LG.taylor_two_var (f : PowerSeries O) :
    (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) O) ^ 2 ∣
      PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) O) f -
        PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) O) f -
        PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) O) (derivative O f) *
          MvPowerSeries.X 1 := by sorry
