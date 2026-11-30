-- Prove2me | Theorems.hex_fe.hex_3b.Thm_GlobalTheory_TorsionForm_Leibniz_d01_base_smul_section_eq_add
-- name    : GlobalTheory.TorsionForm.Leibniz.d01_base_smul_section_eq_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:02:36.983815+00:00
-- url     : https://prove2.me/theorems/fe3b54ab-b693-4304-8ce5-09b7a2c12941
-- title:
--   Leibniz: d01 base smul section eq add
-- statement:
--   The Leibniz construction uses the d01 base smul section eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionBaseFunctionLeibniz.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionBaseFunctionLeibniz.lean#L70-L73

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
  GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
  {ψ : E → ℂ} {r : Pt E g → Ext (n + n + g)} {P : Pt E g}

theorem GlobalTheory.TorsionForm.Leibniz.d01_base_smul_section_eq_add (hψ : DifferentiableAt ℝ ψ P.1) (hr : DifferentiableAt ℝ r P) (w : Pt E g) :
    d01 (fun Q => ψ Q.1 • r Q) P w = ψ P.1 • d01 r P w + d01 ψ P.1 w.1 • r P := by sorry
