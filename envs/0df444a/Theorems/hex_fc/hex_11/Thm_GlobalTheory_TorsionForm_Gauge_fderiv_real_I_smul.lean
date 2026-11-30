-- Prove2me | Theorems.hex_fc.hex_11.Thm_GlobalTheory_TorsionForm_Gauge_fderiv_real_I_smul
-- name    : GlobalTheory.TorsionForm.Gauge.fderiv_real_I_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:33.546815+00:00
-- url     : https://prove2.me/theorems/fc112b76-4a19-5c52-889d-61a860607ec7
-- title:
--   Gauge: fderiv real I smul
-- statement:
--   The Gauge construction uses the fderiv real I smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L12-L15

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.fderiv_real_I_smul {φ : Pt E g → ℂ} {P : Pt E g} (hφ : DifferentiableAt ℂ φ P) (v : Pt E g) :
    fderiv ℝ φ P (Complex.I • v) = Complex.I * fderiv ℝ φ P v := by sorry
