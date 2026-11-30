-- Prove2me | Theorems.hex_f3.hex_4d.Thm_Formalism_MainNotions_FamilyNumericLemmas_kF_mul
-- name    : Formalism.MainNotions.FamilyNumericLemmas.kF_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:27:09.949894+00:00
-- url     : https://prove2.me/theorems/f34d738d-2cf3-43b7-8c25-44a85bf823bb
-- title:
--   Family Numeric Lemmas: k F mul
-- statement:
--   The Family Numeric Lemmas construction uses the k F mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L22-L25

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

theorem Formalism.MainNotions.FamilyNumericLemmas.kF_mul {c : ℝ} (hc : 0 < c) : kF c * (1 - Real.exp (-(c * Real.log 6))) = 1 + Real.exp (-(c * Real.log 6)) := by sorry
