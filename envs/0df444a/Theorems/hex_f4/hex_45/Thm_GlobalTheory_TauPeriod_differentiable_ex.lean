-- Prove2me | Theorems.hex_f4.hex_45.Thm_GlobalTheory_TauPeriod_differentiable_ex
-- name    : GlobalTheory.TauPeriod.differentiable_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:54.610355+00:00
-- url     : https://prove2.me/theorems/f4455525-f086-4721-add1-3ba12bfc453b
-- title:
--   Tau Period: differentiable ex
-- statement:
--   The Tau Period construction uses the differentiable ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegL1Norm.lean#L30-L32

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.differentiable_ex {g : ℕ} (n : Fin g → ℤ) : Differentiable ℂ (ex n) := by sorry
