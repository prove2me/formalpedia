-- Prove2me | Theorems.hex_f4.hex_04.Thm_GlobalTheory_SchrGrowth_phase_apply
-- name    : GlobalTheory.SchrGrowth.phase_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:54:51.554947+00:00
-- url     : https://prove2.me/theorems/f404bda4-cf72-5554-bbfe-f311b3eb94ea
-- title:
--   Schr Growth: phase apply
-- statement:
--   The Schr Growth construction uses the phase apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L58-L59

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrGrowth.phase_apply {P : V → V → ℝ} (h : IsPairing P) (b y : V) :
    phase h b y = -(2 * Real.pi * Complex.I) * ((P y b : ℝ) : ℂ) := by sorry
