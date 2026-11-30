-- Prove2me | Theorems.hex_fa.hex_1d.Thm_GlobalTheory_PieceCov_cm_conj
-- name    : GlobalTheory.PieceCov.cm_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:29.80741+00:00
-- url     : https://prove2.me/theorems/fa1dc5b8-138e-5602-a9d3-64a002751731
-- title:
--   Piece Cov: cm conj
-- statement:
--   The Piece Cov construction uses the cm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L85-L93

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem GlobalTheory.PieceCov.cm_conj {n : ℕ} {κ : Type} (φ : E →+* ℂ) (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P)
    (e : κ → Fin n → E) :
    cm ((starRingEnd ℂ).comp φ) (P.map (starRingEnd ℂ)) e = (cm φ P e).map (starRingEnd ℂ) := by sorry
