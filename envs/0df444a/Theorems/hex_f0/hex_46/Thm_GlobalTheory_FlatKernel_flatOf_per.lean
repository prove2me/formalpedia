-- Prove2me | Theorems.hex_f0.hex_46.Thm_GlobalTheory_FlatKernel_flatOf_per
-- name    : GlobalTheory.FlatKernel.flatOf_per
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:07.028349+00:00
-- url     : https://prove2.me/theorems/f0460ca5-8eb5-4f8f-a6ed-eb77f26e5255
-- title:
--   Flat Kernel: flat Of per
-- statement:
--   The Flat Kernel construction uses the flat Of per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L24-L32

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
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
open GlobalTheory GlobalTheory.FlatKernel
variable {g : ℕ}

theorem GlobalTheory.FlatKernel.flatOf_per {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (τ.map Complex.im).det) (x : Fl g) :
    flatOf τ (per τ x) = x := by sorry
