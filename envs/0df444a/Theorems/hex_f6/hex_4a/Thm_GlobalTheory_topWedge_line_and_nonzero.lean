-- Prove2me | Theorems.hex_f6.hex_4a.Thm_GlobalTheory_topWedge_line_and_nonzero
-- name    : GlobalTheory.topWedge_line_and_nonzero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:07.402436+00:00
-- url     : https://prove2.me/theorems/f64ae2d6-fc6c-4350-9e26-5341da21d66a
-- title:
--   Global Theory: top Wedge line and nonzero
-- statement:
--   The Global Theory construction uses the top Wedge line and nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerTopFinrankOne.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerTopFinrankOne.lean#L7-L30

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_93.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.topWedge_line_and_nonzero : ∀ (C : Type) [Field C] (V : Type) [AddCommGroup V] [Module C V] (h N : ℕ) (g : Fin h → V), Submodule.span C (Set.range g) = ⊤ → Module.finrank C V = N → Module.finrank C (⋀[C]^N V) = 1 ∧ ∃ s : Fin N → Fin h, exteriorPower.ιMulti C N (g ∘ s) ≠ 0 := by sorry
