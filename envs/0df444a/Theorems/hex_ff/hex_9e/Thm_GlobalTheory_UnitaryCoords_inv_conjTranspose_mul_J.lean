-- Prove2me | Theorems.hex_ff.hex_9e.Thm_GlobalTheory_UnitaryCoords_inv_conjTranspose_mul_J
-- name    : GlobalTheory.UnitaryCoords.inv_conjTranspose_mul_J
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:04.664653+00:00
-- url     : https://prove2.me/theorems/ff9e2a04-b092-5691-bf46-3de144b0cdf3
-- title:
--   Unitary Coords: inv conj Transpose mul J
-- statement:
--   The Unitary Coords construction uses the inv conj Transpose mul J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L46-L48

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_97.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCoords
open Formalism.REAL

theorem GlobalTheory.UnitaryCoords.inv_conjTranspose_mul_J {n : ℕ} {ε : Fin n → Bool} (a : UJ ε) :
    (uMat a⁻¹)ᴴ * Jm ε = Jm ε * uMat a := by sorry
