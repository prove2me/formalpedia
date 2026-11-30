-- Prove2me | Theorems.hex_dc.hex_a2.Thm_GlobalTheory_Count_Test_mem_lamX
-- name    : GlobalTheory.Count.Test.mem_lamX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:44:30.868725+00:00
-- url     : https://prove2.me/theorems/dca2cd70-5bf9-5771-924b-38c99bb8ef8c
-- title:
--   Test: mem lam X
-- statement:
--   The Test construction uses the mem lam X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L35-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L35-L64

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
variable (I : AutInst)

theorem GlobalTheory.Count.Test.mem_lamX (x : I.GA) (y : Fin I.n → I.E) : y ∈ lamX I x ↔
    I.fmat x.2⁻¹ *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) ∈ I.Lf := by sorry
