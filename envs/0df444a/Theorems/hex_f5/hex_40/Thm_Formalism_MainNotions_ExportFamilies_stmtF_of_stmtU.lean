-- Prove2me | Theorems.hex_f5.hex_40.Thm_Formalism_MainNotions_ExportFamilies_stmtF_of_stmtU
-- name    : Formalism.MainNotions.ExportFamilies.stmtF_of_stmtU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:38.024369+00:00
-- url     : https://prove2.me/theorems/f5409c97-1aaa-563f-83c8-11263b7bac1a
-- title:
--   Export Families: stmt F of stmt U
-- statement:
--   The Export Families construction uses the stmt F of stmt U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementFamilies/ExportFamilies.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementFamilies/ExportFamilies.lean#L47-L47

import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ExportFamilies
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ExportFamilies.stmtF_of_stmtU {eps : ℝ} (h : UniformExportStatement eps) (Fm : FamP eps) : KudlaFamilyStatement Fm := by sorry
