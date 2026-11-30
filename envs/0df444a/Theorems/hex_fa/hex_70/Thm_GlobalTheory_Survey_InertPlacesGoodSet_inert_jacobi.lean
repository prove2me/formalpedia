-- Prove2me | Theorems.hex_fa.hex_70.Thm_GlobalTheory_Survey_InertPlacesGoodSet_inert_jacobi
-- name    : GlobalTheory.Survey.InertPlacesGoodSet.inert_jacobi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:17:53.759645+00:00
-- url     : https://prove2.me/theorems/fa703a25-90e3-5de7-8e31-584e3211c088
-- title:
--   Inert Places Good Set: inert jacobi
-- statement:
--   The Inert Places Good Set construction uses the inert jacobi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/InertPlacesGoodSet.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/InertPlacesGoodSet.lean#L14-L20

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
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

theorem GlobalTheory.Survey.InertPlacesGoodSet.inert_jacobi {D : D7} {l : ℕ} (h : TwistedPlaces.InertK D l) :
    l ∉ D.host.small ∧ l ≠ D.host.q ∧ l ≠ D.host.d ∧ jacobiSym (-(D.host.d : ℤ)) l ≠ 1 := by sorry
