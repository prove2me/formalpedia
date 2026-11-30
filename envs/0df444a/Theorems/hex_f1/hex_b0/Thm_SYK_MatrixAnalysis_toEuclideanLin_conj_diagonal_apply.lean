-- Prove2me | Theorems.hex_f1.hex_b0.Thm_SYK_MatrixAnalysis_toEuclideanLin_conj_diagonal_apply
-- name    : SYK.MatrixAnalysis.toEuclideanLin_conj_diagonal_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:38.337844+00:00
-- url     : https://prove2.me/theorems/f1b0d00b-d2f3-50de-b285-09f0a6787c97
-- title:
--   Matrix Analysis: to Euclidean Lin conj diagonal apply
-- statement:
--   A matrix diagonalized by the eigenvector unitary of a Hermitian matrix acts diagonally on the
--   corresponding eigenbasis.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L841-L859
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L841-L859

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem SYK.MatrixAnalysis.toEuclideanLin_conj_diagonal_apply (H : Matrix n n 𝕜) (hH : H.IsHermitian)
    (ν : n → ℝ) (j : n) :
    Matrix.toEuclideanLin ((↑hH.eigenvectorUnitary : Matrix n n 𝕜) *
        Matrix.diagonal (fun i => (ν i : 𝕜)) * star (↑hH.eigenvectorUnitary : Matrix n n 𝕜))
      (hH.eigenvectorBasis j) = (ν j : 𝕜) • hH.eigenvectorBasis j := by sorry
