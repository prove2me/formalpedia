-- Prove2me | Theorems.hex_fc.hex_c2.Thm_BookProof_ShiftedQuadraticDegenerate_diagonal_mulVec_diagShiftVec
-- name    : BookProof.ShiftedQuadraticDegenerate.diagonal_mulVec_diagShiftVec
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T22:59:41.314189+00:00
-- url     : https://prove2.me/theorems/fcc282b4-cb5f-4441-919d-54df2fbb9aab
-- title:
--   `BookProof.ShiftedQuadraticDegenerate.diagonal_mulVec_diagShiftVec` {c w : Fin d → ℝ} (hcw : ∀ i, c i = 0 → w i = 0) (i : Fin d) : ∑ j, (Matrix.diagonal c) i j * (diagShiftVec c w)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticDegenerate`.
--
--   `BookProof.ShiftedQuadraticDegenerate.diagonal_mulVec_diagShiftVec` {c w : Fin d → ℝ} (hcw : ∀ i, c i = 0 → w i = 0) (i : Fin d) : ∑ j, (Matrix.diagonal c) i j * (diagShiftVec c w) j = w i
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticDegenerate.diagonal_mulVec_diagShiftVec`.

-- Generated from ChapterShiftedQuadraticDegenerate.lean — theorem BookProof.ShiftedQuadraticDegenerate.diagonal_mulVec_diagShiftVec
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Mathlib
import Definitions.hex_3a.hex_3f.Def_ChapterShiftedQuadraticDegenerate
open BookProof.ShiftedQuadraticDegenerate



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.ShiftedQuadraticMatrix
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.StoneEigenflow

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadraticDegenerate.diagonal_mulVec_diagShiftVec {c w : Fin d → ℝ} (hcw : ∀ i, c i = 0 → w i = 0)
    (i : Fin d) : ∑ j, (Matrix.diagonal c) i j * (diagShiftVec c w) j = w i := by sorry
