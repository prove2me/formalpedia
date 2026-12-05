-- Prove2me | solution 1 for QIT.MatrixMap.opNorm_contract_ofKraus_of_unital_on_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:39.040775+00:00
-- url     : https://prove2.me/submissions/6940697e-b060-4a58-ae18-6edbfd0a98c6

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
import Theorems.hex_85.hex_4c.Thm_QIT_MatrixMap_cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one
import Theorems.hex_bb.hex_0e.Thm_QIT_MatrixMap_krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one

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











/-- Turning a Schrödinger-picture Kraus family into a Heisenberg adjoint of the
conjugate-transpose family recovers the original Kraus map. -/
theorem krausAdjoint_conjTranspose_family_eq_ofKraus
    {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) (X : CMatrix a) :
    MatrixMap.krausAdjoint (fun k => Matrix.conjTranspose (K k)) X =
      MatrixMap.ofKraus K X := by
  unfold MatrixMap.krausAdjoint MatrixMap.ofKraus
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.conjTranspose_conjTranspose]

/-- Kadison-Schwarz inequality for a unital Kraus map in Schrödinger picture.

It is obtained by applying the existing Heisenberg-adjoint Kadison-Schwarz
lemma to the conjugate-transpose Kraus family. -/
theorem ofKraus_conjTranspose_mul_self_le_of_unital
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hUnital : MatrixMap.ofKraus K (1 : CMatrix a) = (1 : CMatrix b))
    (X : CMatrix a) :
    Matrix.conjTranspose (MatrixMap.ofKraus K X) * MatrixMap.ofKraus K X ≤
      MatrixMap.ofKraus K (Matrix.conjTranspose X * X) := by
  let L : κ → Matrix a b ℂ := fun k => Matrix.conjTranspose (K k)
  have hLone : MatrixMap.krausAdjoint L (1 : CMatrix a) = (1 : CMatrix b) := by
    simpa [L, krausAdjoint_conjTranspose_family_eq_ofKraus] using hUnital
  have hKS :=
    MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
      L hLone X
  simpa [L, krausAdjoint_conjTranspose_family_eq_ofKraus] using hKS







end L2OperatorEndpoint





















end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State

























end State

end

end QIT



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

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































open QIT
open QIT.MatrixMap



open scoped Matrix.Norms.L2Operator

theorem solution
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hUnital : MatrixMap.ofKraus K (1 : CMatrix a) = (1 : CMatrix b))
    {X : CMatrix a} (hX : Matrix.conjTranspose X * X ≤ 1) :
    ‖MatrixMap.ofKraus K X‖ ≤ (1 : ℝ) := by
  have hKS := ofKraus_conjTranspose_mul_self_le_of_unital K hUnital X
  have hsub_pos : (1 - Matrix.conjTranspose X * X).PosSemidef := by
    simpa [Matrix.le_iff] using hX
  have hmap_sub_pos :
      (MatrixMap.ofKraus K (1 - Matrix.conjTranspose X * X)).PosSemidef :=
    MatrixMap.ofKraus_mapsPositive K (1 - Matrix.conjTranspose X * X) hsub_pos
  have hmap_le_one :
      MatrixMap.ofKraus K (Matrix.conjTranspose X * X) ≤ (1 : CMatrix b) := by
    rw [Matrix.le_iff]
    simpa [map_sub, hUnital] using hmap_sub_pos
  have hY_le_one :
      Matrix.conjTranspose (MatrixMap.ofKraus K X) * MatrixMap.ofKraus K X ≤
        (1 : CMatrix b) :=
    hKS.trans hmap_le_one
  exact cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one
    (MatrixMap.ofKraus K X) hY_le_one
