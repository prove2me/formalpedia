-- Prove2me | Theorems.hex_e6.hex_fc.Thm_GlobalTheory_ReframeVert_differentiableAt_inv_apply
-- name    : GlobalTheory.ReframeVert.differentiableAt_inv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:04:16.55792+00:00
-- url     : https://prove2.me/theorems/e6fc8586-c028-54b8-8c26-64f170e286d9
-- title:
--   Reframe Vert: differentiable At inv apply
-- statement:
--   The Reframe Vert construction uses the differentiable At inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReframeVerticalDerivative.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReframeVerticalDerivative.lean#L15-L25

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReframeVert

theorem GlobalTheory.ReframeVert.differentiableAt_inv_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {n : Type}
    [Fintype n] [DecidableEq n] (f : F → Matrix n n ℂ) (x : F)
    (hf : ∀ i j, DifferentiableAt ℂ (fun y => f y i j) x) (hu : IsUnit (f x)) (i j : n) :
    DifferentiableAt ℂ (fun y => (f y)⁻¹ i j) x := by sorry
