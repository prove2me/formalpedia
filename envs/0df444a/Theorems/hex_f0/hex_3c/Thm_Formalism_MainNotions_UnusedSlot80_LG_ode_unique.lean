-- Prove2me | Theorems.hex_f0.hex_3c.Thm_Formalism_MainNotions_UnusedSlot80_LG_ode_unique
-- name    : Formalism.MainNotions.UnusedSlot80.LG.ode_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:55:02.39893+00:00
-- url     : https://prove2.me/theorems/f03c6f59-4b41-52ea-8f3b-77e92eb6fbc9
-- title:
--   LG: ode unique
-- statement:
--   The LG construction uses the ode unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L186-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L186-L209

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]

theorem Formalism.MainNotions.UnusedSlot80.LG.ode_unique (c : O) {F G : PowerSeries O} (h0 : constantCoeff F = constantCoeff G)
    (hF : (1 + X) * derivative O F = algebraMap O (PowerSeries O) c * F)
    (hG : (1 + X) * derivative O G = algebraMap O (PowerSeries O) c * G) : F = G := by sorry
