-- Prove2me | Theorems.hex_e9.hex_63.Thm_GlobalTheory_TorsionForm_Gauge_superconn_congr
-- name    : GlobalTheory.TorsionForm.Gauge.superconn_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:48.795131+00:00
-- url     : https://prove2.me/theorems/e963f15d-95cc-5a05-8f8b-fda411a466f2
-- title:
--   Gauge: superconn congr
-- statement:
--   The Gauge construction uses the superconn congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L22-L28

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr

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

theorem GlobalTheory.TorsionForm.Gauge.superconn_congr (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    {s₁ s₂ : Pt E g → Ext (n + n + g)} {P : Pt E g} (hs : s₁ =ᶠ[𝓝 P] s₂) :
    superconn τ h β u s₁ =ᶠ[𝓝 P] superconn τ h β u s₂ := by sorry
