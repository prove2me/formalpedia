-- Prove2me | Theorems.hex_f5.hex_0f.Thm_SYK_MatrixAnalysis_eigenvalues_eq_of_basis
-- name    : SYK.MatrixAnalysis.eigenvalues_eq_of_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:37.2728+00:00
-- url     : https://prove2.me/theorems/f50fb6d0-9e4b-5044-98e6-58af72e6259a
-- title:
--   Matrix Analysis: eigenvalues eq of basis
-- statement:
--   Eigenvalues are determined by any orthonormal eigenbasis with antitone eigenvalues.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L132-L148
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L132-L148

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
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem SYK.MatrixAnalysis.eigenvalues_eq_of_basis (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (e : OrthonormalBasis (Fin n) 𝕜 E) (ν : Fin n → ℝ)
    (hν : Antitone ν) (he : ∀ j, T (e j) = (ν j : 𝕜) • e j) :
    hT.eigenvalues hn = ν := by sorry
