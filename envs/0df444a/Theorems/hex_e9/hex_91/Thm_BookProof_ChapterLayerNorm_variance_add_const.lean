-- Prove2me | Theorems.hex_e9.hex_91.Thm_BookProof_ChapterLayerNorm_variance_add_const
-- name    : BookProof.ChapterLayerNorm.variance_add_const
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:24:47.429444+00:00
-- url     : https://prove2.me/theorems/e9913b32-8476-4931-8636-5991e7f090d3
-- title:
--   `BookProof.ChapterLayerNorm.variance_add_const` (hd : 0 < d) (x : Fin d → ℝ) (c : ℝ) : variance (fun i => x i + c) = variance x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLayerNorm`.
--
--   `BookProof.ChapterLayerNorm.variance_add_const` (hd : 0 < d) (x : Fin d → ℝ) (c : ℝ) : variance (fun i => x i + c) = variance x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterLayerNorm.variance_add_const`.

-- Generated from ChapterLayerNorm.lean — theorem BookProof.ChapterLayerNorm.variance_add_const
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_b2.hex_4b.Def_ChapterLayerNorm
import Definitions.hex_5e.hex_75.Def_ChapterTotalVariance
open ChapterTotalVariance
open BookProof.ChapterLayerNorm


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {d : ℕ}

theorem BookProof.ChapterLayerNorm.variance_add_const (hd : 0 < d) (x : Fin d → ℝ) (c : ℝ) :
    variance (fun i => x i + c) = variance x := by sorry
