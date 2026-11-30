-- Prove2me | Theorems.hex_f2.hex_d1.Thm_GlobalTheory_FlatClosed_contDiffAt_flat
-- name    : GlobalTheory.FlatClosed.contDiffAt_flat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:06.952079+00:00
-- url     : https://prove2.me/theorems/f2d1ace4-636f-4ff4-99d3-f37dbe744c6b
-- title:
--   Flat Closed: cont Diff At flat
-- statement:
--   The Flat Closed construction uses the cont Diff At flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L33-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L33-L62

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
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
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}

theorem GlobalTheory.FlatClosed.contDiffAt_flat {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ)
    {P : Pt E g} (hP : P ∈ cov B g) : ContDiffAt ℝ ∞ (flat τ) P := by sorry
