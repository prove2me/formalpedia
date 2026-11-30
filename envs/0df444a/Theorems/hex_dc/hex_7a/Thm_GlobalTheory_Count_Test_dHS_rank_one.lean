-- Prove2me | Theorems.hex_dc.hex_7a.Thm_GlobalTheory_Count_Test_dHS_rank_one
-- name    : GlobalTheory.Count.Test.dHS_rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:20:49.427561+00:00
-- url     : https://prove2.me/theorems/dc7a53ce-168e-569c-9d36-cd6838b1dbae
-- title:
--   Test: d HS rank one
-- statement:
--   The Test construction uses the d HS rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L13-L24

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Test
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.Count.Test.dHS_rank_one (z : ℂ) : dHS (!![z] : Matrix (Fin 1) (Fin 1) ℂ) = |Real.log ‖z‖| := by sorry
