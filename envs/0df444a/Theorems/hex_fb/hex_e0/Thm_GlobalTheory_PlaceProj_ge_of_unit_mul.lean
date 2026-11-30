-- Prove2me | Theorems.hex_fb.hex_e0.Thm_GlobalTheory_PlaceProj_ge_of_unit_mul
-- name    : GlobalTheory.PlaceProj.ge_of_unit_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:02:33.374111+00:00
-- url     : https://prove2.me/theorems/fbe0d1e5-0d51-57ab-9d87-0ea6ff319629
-- title:
--   Place Proj: ge of unit mul
-- statement:
--   The Place Proj construction uses the ge of unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L66-L68

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}

theorem GlobalTheory.PlaceProj.ge_of_unit_mul {w : ℝ} {u a : C} (hu : V.v u = 0) (h : V.Ge w (u * a)) : V.Ge w a := by sorry
