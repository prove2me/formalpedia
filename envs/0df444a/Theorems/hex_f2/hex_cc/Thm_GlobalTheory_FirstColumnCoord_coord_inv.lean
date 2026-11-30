-- Prove2me | Theorems.hex_f2.hex_cc.Thm_GlobalTheory_FirstColumnCoord_coord_inv
-- name    : GlobalTheory.FirstColumnCoord.coord_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:00.606408+00:00
-- url     : https://prove2.me/theorems/f2cc301e-9b27-578f-baab-c507e2ad86d9
-- title:
--   First Column Coord: coord inv
-- statement:
--   The First Column Coord construction uses the coord inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L120-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L120-L139

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
include hs

theorem GlobalTheory.FirstColumnCoord.coord_inv (x : Fin (k + 1) → ℂ) (hx : x ≠ 0) (h : Matrix (Fin k) (Fin k) ℂ) (hh : h.det ≠ 0)
    (T : Fin k → ℂ) :
    xc (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = x ∧ hL s (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = h ∧
      TL s (blk h (T ᵥ* h) * (Matrix.of (s x))⁻¹) = T := by sorry
