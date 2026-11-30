-- Prove2me | Theorems.hex_e1.hex_d8.Thm_GlobalTheory_flatcoord_re_vecMul
-- name    : GlobalTheory.flatcoord_re_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:50.508423+00:00
-- url     : https://prove2.me/theorems/e1d8740e-523a-4aa5-8887-3f51550a2232
-- title:
--   Global Theory: flatcoord re vec Mul
-- statement:
--   The Global Theory construction uses the flatcoord re vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodTorusFlatCoordsInverse.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodTorusFlatCoordsInverse.lean#L8-L10

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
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
open GlobalTheory

theorem GlobalTheory.flatcoord_re_vecMul {g : ℕ} (p : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    (((fun k => (p k : ℂ)) ᵥ* τ) i).re = (p ᵥ* τ.map Complex.re) i := by sorry
