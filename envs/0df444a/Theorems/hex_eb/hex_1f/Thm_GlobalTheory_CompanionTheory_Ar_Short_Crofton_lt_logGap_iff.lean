-- Prove2me | Theorems.hex_eb.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_lt_logGap_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.lt_logGap_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:24.690482+00:00
-- url     : https://prove2.me/theorems/eb1f51ef-805a-5c42-aa17-5dfdc9e9b01d
-- title:
--   Crofton: lt log Gap iff
-- statement:
--   The Crofton construction uses the lt log Gap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L50-L67

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_ae.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LogGapMeasurableScaleStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
noncomputable section
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.lt_logGap_iff (h : HermNorm n) {u : Fin n → ℂ} (hu : u ≠ 0) {s : ℝ≥0∞} (hs : s ≠ ⊤)
    (y : EuclideanSpace ℂ (Fin n)) :
    s < logGap h u y ↔
      ‖∑ j, u j * h.pointOf y j‖ < Real.exp (-s.toReal) * h.norm u * ‖y‖ := by sorry
