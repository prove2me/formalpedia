-- Prove2me | Theorems.hex_e7.hex_b7.Thm_Formalism_MainNotions_FamilyNumericLemmas_cyl_univ
-- name    : Formalism.MainNotions.FamilyNumericLemmas.cyl_univ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:17:42.435974+00:00
-- url     : https://prove2.me/theorems/e7b7688b-21e9-5955-beff-7440da1bff53
-- title:
--   Family Numeric Lemmas: cyl univ
-- statement:
--   The Family Numeric Lemmas construction uses the cyl univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L27-L28

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FamilyNumericLemmas
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Filter Topology

theorem Formalism.MainNotions.FamilyNumericLemmas.cyl_univ (D : D7) (k : Fin 2) : cyl D k Set.univ = Set.univ := by sorry
