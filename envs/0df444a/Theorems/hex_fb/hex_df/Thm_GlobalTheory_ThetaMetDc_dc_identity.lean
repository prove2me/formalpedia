-- Prove2me | Theorems.hex_fb.hex_df.Thm_GlobalTheory_ThetaMetDc_dc_identity
-- name    : GlobalTheory.ThetaMetDc.dc_identity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:08.591532+00:00
-- url     : https://prove2.me/theorems/fbdf7c55-23db-5645-ace6-6232a76c5ac0
-- title:
--   Theta Met Dc: dc identity
-- statement:
--   The Theta Met Dc construction uses the dc identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormFderivComplex.lean#L54-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormFderivComplex.lean#L54-L173

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Definitions.hex_19.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetDc

theorem GlobalTheory.ThetaMetDc.dc_identity : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ P ∈ cov B g, ∀ v : Pt E g, fderiv ℝ (quad τ) P (Complex.I • v) = fderiv ℝ (reQuad τ) P v + 2 * ∑ i, flat τ P (Sum.inl i) * dflat τ P v (Sum.inr i) := by sorry
