-- Prove2me | Theorems.hex_de.hex_21.Thm_GlobalTheory_TorsionForm_TranslInv_contDiffOn_per
-- name    : GlobalTheory.TorsionForm.TranslInv.contDiffOn_per
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:13:08.732993+00:00
-- url     : https://prove2.me/theorems/de21a4e2-8181-4bee-9fa7-d93819157788
-- title:
--   Transl Inv: cont Diff On per
-- statement:
--   The Transl Inv construction uses the cont Diff On per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralAddRight.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralAddRight.lean#L24-L31

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.TranslInv.contDiffOn_per [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ)
    (x : Fl g) : ContDiffOn ℝ ∞ (fun b => per (τ b) x) B := by sorry
