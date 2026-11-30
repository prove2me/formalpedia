-- Prove2me | Theorems.hex_db.hex_f6.Thm_BookProof_UnboundedSpectralModel_exists_resOp_eq_inc
-- name    : BookProof.UnboundedSpectralModel.exists_resOp_eq_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T13:59:48.057426+00:00
-- url     : https://prove2.me/theorems/dbf6940a-7c73-49c2-b0f5-da828174c459
-- title:
--   `BookProof.UnboundedSpectralModel.exists_resOp_eq_inc` (T : UnboundedSelfAdjoint H) {x : H} (hx : x ∈ T.domain) : ∃ y : H, resOp T y = x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterUnboundedSpectralModel`.
--
--   `BookProof.UnboundedSpectralModel.exists_resOp_eq_inc` (T : UnboundedSelfAdjoint H) {x : H} (hx : x ∈ T.domain) : ∃ y : H, resOp T y = x
--
--   Formalization note: Lean 4 identifier `BookProof.UnboundedSpectralModel.exists_resOp_eq_inc`.
--
--   Replaces the unuploadable node `BookProof_UnboundedSpectralModel_exists_resOp_eq`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterUnboundedSpectralModel.lean — theorem BookProof.UnboundedSpectralModel.exists_resOp_eq_inc
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
import Mathlib
import Definitions.hex_9f.hex_b3.Def_ChapterUnboundedSpectralModel
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.UnboundedSpectralModel


noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace


open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent
open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem BookProof.UnboundedSpectralModel.exists_resOp_eq_inc (T : UnboundedSelfAdjoint H) {x : H} (hx : x ∈ T.domain) :
    ∃ y : H, resOp T y = x := by sorry
