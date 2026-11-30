-- Prove2me | Theorems.hex_df.hex_c6.Thm_Formalism_MainNotions_N_archimedean_signature_matching_of_liftingTheory
-- name    : Formalism.MainNotions.N.archimedean_signature_matching_of_liftingTheory
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:42:42.080563+00:00
-- url     : https://prove2.me/theorems/dfc6d112-ff41-5b02-b487-7d21850b504a
-- title:
--   N: archimedean signature matching of lifting Theory
-- statement:
--   The N construction uses the archimedean signature matching of lifting Theory property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfLiftingTheory.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfLiftingTheory.lean#L29-L33

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions

theorem Formalism.MainNotions.N.archimedean_signature_matching_of_liftingTheory (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (CA : ℝ) (CB : ℝ) (CK : ℝ) (C : ℝ)
    (h54 : Formalism.MainNotions.LiftingTheory.aux₃ D HW F C CA CB CK) :
    Formalism.MainNotions.ElementDenominator.ArchimedeanSignatureMatching D HW F CA CB CK := by sorry
