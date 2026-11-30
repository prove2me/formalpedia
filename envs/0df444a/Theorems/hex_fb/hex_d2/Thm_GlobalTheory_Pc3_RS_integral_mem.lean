-- Prove2me | Theorems.hex_fb.hex_d2.Thm_GlobalTheory_Pc3_RS_integral_mem
-- name    : GlobalTheory.Pc3.RS.integral_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:06:45.126924+00:00
-- url     : https://prove2.me/theorems/fbd22dcd-37b4-4954-9e60-801142163db1
-- title:
--   RS: integral mem
-- statement:
--   The RS construction uses the integral mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsLastRest.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsLastRest.lean#L36-L68

import Mathlib
import Definitions.hex_f4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.Pc3 GlobalTheory.Pc3.RS

theorem GlobalTheory.Pc3.RS.integral_mem {X Y : Type} [MeasurableSpace Y] (μ : Measure Y) (W : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ W] (G : Y → X → ℂ) (hG : ∀ y, G y ∈ W) (hi : ∀ x, Integrable (fun y => G y x) μ) :
    (fun x => ∫ y, G y x ∂μ) ∈ W := by sorry
