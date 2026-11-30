-- Prove2me | Theorems.hex_f7.hex_17.Thm_GlobalTheory_SympFlatChange_flat_reframe
-- name    : GlobalTheory.SympFlatChange.flat_reframe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:18:42.742131+00:00
-- url     : https://prove2.me/theorems/f717680d-e5d5-5f9f-9f53-53879d6ada18
-- title:
--   Symp Flat Change: flat reframe
-- statement:
--   The Symp Flat Change construction uses the flat reframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L157-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L157-L189

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange

theorem GlobalTheory.SympFlatChange.flat_reframe {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (γ : Sp g) (P : Pt E g) (hP : P ∈ cov B g) :
    flat (fun b => moeb γ (τ b)) (reframe τ γ P) = flat τ P ᵥ* (γ⁻¹).mat ∧
      pull (reframe τ γ) (om0 fun b => moeb γ (τ b)) P = om0 τ P := by sorry
