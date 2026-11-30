-- Prove2me | Theorems.hex_ed.hex_43.Thm_GlobalTheory_PrimLift_exists_primitive_of_simplyConnected
-- name    : GlobalTheory.PrimLift.exists_primitive_of_simplyConnected
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:37.242574+00:00
-- url     : https://prove2.me/theorems/ed434305-d446-4be1-8043-d153f8e3750b
-- title:
--   Prim Lift: exists primitive of simply Connected
-- statement:
--   The Prim Lift construction uses the exists primitive of simply Connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneForm.lean#L39-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneForm.lean#L39-L83

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMapStatement
import Definitions.hex_2d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitiveStatement
import Definitions.hex_ce.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
open Metric Set Topology

theorem GlobalTheory.PrimLift.exists_primitive_of_simplyConnected : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set V} (w₁ : V → V →L[ℝ] ℂ), IsOpen U → SimplyConnectedSpace U → ContDiffOn ℝ 1 w₁ U → (∀ a ∈ U, ∀ x y : V, fderiv ℝ w₁ a x y = fderiv ℝ w₁ a y x) → ∃ F : V → ℂ, ∀ a ∈ U, HasFDerivAt F (w₁ a) a := by sorry
