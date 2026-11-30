-- Prove2me | Theorems.hex_e0.hex_5a.Thm_GlobalTheory_TorsionForm_Gauge_phi_slice_contDiff
-- name    : GlobalTheory.TorsionForm.Gauge.phi_slice_contDiff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:49.929148+00:00
-- url     : https://prove2.me/theorems/e05acbee-2847-543e-93d1-adc025009a5b
-- title:
--   Gauge: phi slice cont Diff
-- statement:
--   The Gauge construction uses the phi slice cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L46-L50

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm.Gauge
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.phi_slice_contDiff [FiniteDimensional ℂ E] {B : Set E} {φ : Pt E g → ℂ} (hB : IsOpen B)
    {b : E} (hb : b ∈ B) (hφ : DifferentiableOn ℂ φ (cov B g)) :
    ContDiff ℝ ∞ (fun y : Fin g → ℂ => φ (b, y)) := by sorry
