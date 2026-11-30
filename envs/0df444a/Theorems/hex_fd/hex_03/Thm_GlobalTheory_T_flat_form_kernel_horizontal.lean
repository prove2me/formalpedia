-- Prove2me | Theorems.hex_fd.hex_03.Thm_GlobalTheory_T_flat_form_kernel_horizontal
-- name    : GlobalTheory.T.flat_form_kernel_horizontal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:22:00.611505+00:00
-- url     : https://prove2.me/theorems/fd034e2e-32f1-4527-9ca4-6784bdc2cd0c
-- title:
--   T: flat form kernel horizontal
-- statement:
--   The T construction uses the flat form kernel horizontal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontalStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_form_kernel_horizontal : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → (∀ P ∈ cov B g, ∀ v : Pt E g, (∀ w : Fin g → ℂ, om0 τ P ![v, (0, w)] = 0) ↔ dflat τ P v = 0) ∧ (∀ P ∈ cov B g, (∀ v : Pt E g, dflat τ P v = 0 → dflat τ P (Complex.I • v) = 0) ∧ ∀ u : E, ∃! w : Fin g → ℂ, dflat τ P (u, w) = 0) := by sorry
