-- Prove2me | Theorems.hex_f8.hex_ae.Thm_GlobalTheory_Survey_InertPlacesGoodSet_eleven_le
-- name    : GlobalTheory.Survey.InertPlacesGoodSet.eleven_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:58.154368+00:00
-- url     : https://prove2.me/theorems/f8aea9c8-37f2-587a-84aa-e6cd9ed696d0
-- title:
--   Inert Places Good Set: eleven le
-- statement:
--   The Inert Places Good Set construction uses the eleven le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/InertPlacesGoodSet.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/InertPlacesGoodSet.lean#L22-L24

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
import Theorems.hex_d1.hex_b2.Thm_Formalism_MainNotions_SizesAt_eleven_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.InertPlacesGoodSet
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Module

theorem GlobalTheory.Survey.InertPlacesGoodSet.eleven_le {D : D7} {l : ℕ} (hl : l.Prime) (h : TwistedPlaces.InertK D l) (hs : 10 ≤ D.host.splitBound) : 11 ≤ l := by sorry
