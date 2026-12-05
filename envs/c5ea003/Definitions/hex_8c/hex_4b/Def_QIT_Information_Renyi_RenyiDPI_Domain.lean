-- Prove2me | Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
-- name    : QIT_Information_Renyi_RenyiDPI_Domain
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:05:19.410736+00:00
-- url     : https://prove2.me/theorems/8c4baf64-f48e-5646-b90e-ac4ec98d951c
-- title:
--   Sandwiched Renyi DPI domain support
-- statement:
--   Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
--   finite-channel power inequalities, and dual-parameter algebra.
--
--   The unitary acting as identity on the left tensor factor and as `U` on the right tensor factor.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/Domain.lean

import Definitions.hex_b8.hex_cd.Def_QIT_Information_Renyi_Renyi
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator

local instance cMatrixNonUnitalCStarAlgebraForEndpoint (n : Type*) [Fintype n]
    [DecidableEq n] : NonUnitalCStarAlgebra (Matrix n n ℂ) := ⟨⟩

local instance cMatrixCStarAlgebraForEndpoint (n : Type*) [Fintype n]
    [DecidableEq n] : CStarAlgebra (Matrix n n ℂ) := ⟨⟩

















end L2OperatorEndpoint





















end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State

omit [Fintype a] in
theorem cMatrix_real_smul_one_posDef_local {r : ℝ} (hr : 0 < r) :
    (r • (1 : CMatrix a)).PosDef := by
  rw [show r • (1 : CMatrix a) = Matrix.diagonal (fun _ : a => (r : ℂ)) by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast hr



omit [Fintype a] in
theorem cMatrix_posSemidef_add_pos_smul_one_posDef {A : CMatrix a}
    (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + ε • (1 : CMatrix a)).PosDef :=
  Matrix.PosDef.posSemidef_add hA
    (cMatrix_real_smul_one_posDef_local (a := a) hε)













/-- The unitary acting as identity on the left tensor factor and as `U` on the
right tensor factor. -/
def localRightUnitary (U : Matrix.unitaryGroup b ℂ) :
    Matrix.unitaryGroup (Prod a b) ℂ :=
  ⟨Matrix.kronecker (1 : CMatrix a) (U : CMatrix b), by
    let I : Matrix.unitaryGroup a ℂ := ⟨1, by simp⟩
    simpa using Matrix.kronecker_mem_unitary I.2 U.2⟩

@[simp] theorem localRightUnitary_coe (U : Matrix.unitaryGroup b ℂ) :
    (localRightUnitary (a := a) U : CMatrix (Prod a b)) =
      Matrix.kronecker (1 : CMatrix a) (U : CMatrix b) := rfl



end State

end

end QIT


