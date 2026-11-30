-- Prove2me | Theorems.hex_ed.hex_29.Thm_GlobalTheory_FlagLeviRange_proj_conjTranspose
-- name    : GlobalTheory.FlagLeviRange.proj_conjTranspose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:27.664398+00:00
-- url     : https://prove2.me/theorems/ed2904ff-4c49-5862-9fdd-ae67d97bddf8
-- title:
--   Flag Levi Range: proj conj Transpose
-- statement:
--   The Flag Levi Range construction uses the proj conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaxCompactInterLeviIffFrame.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaxCompactInterLeviIffFrame.lean#L13-L17

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_40.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagLeviRange
variable {n a : ℕ} {j : Fin a → ℕ}

theorem GlobalTheory.FlagLeviRange.proj_conjTranspose (T : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (l : ℕ) : (proj T l)ᴴ = proj T l := by sorry
