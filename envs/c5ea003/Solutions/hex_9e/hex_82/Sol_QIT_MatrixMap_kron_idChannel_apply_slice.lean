-- Prove2me | solution 1 for QIT.MatrixMap.kron_idChannel_apply_slice
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:07.590419+00:00
-- url     : https://prove2.me/submissions/33a4396e-79f9-44e5-b9a0-35cb3739bde8

import Definitions.hex_b7.hex_24.Def_QIT_Channels_Diamond
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Source-shaped diamond trace distance for finite channels

This module supplies the finite-dimensional channel-difference and
diamond-distance-shaped API needed by the post-selection route.  The numerical
quantity is specialized to the finite-dimensional source statement: the
reference system is a copy of the input system, matching the CKR observation
that the supremum in the diamond norm is attained at input dimension.
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w x



open QIT
open QIT.MatrixMap

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]



























variable (a b)





variable {a b}

theorem solution {r : Type w} [Fintype r] [DecidableEq r]
    (Φ : MatrixMap a b) (X : CMatrix (Prod a r)) (br br' : Prod b r) :
    MatrixMap.kron Φ (Channel.idChannel r).map X br br' =
      Φ (fun i i' => X (i, br.2) (i', br'.2)) br.1 br'.1 := by
  classical
  rw [map_eq_sum_single Φ (fun i i' => X (i, br.2) (i', br'.2))]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp only [MatrixMap.kron, Channel.idChannel, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
    Matrix.single]
  rw [Finset.sum_eq_single br.2]
  · rw [Finset.sum_eq_single br'.2]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hnot
      simp at hnot
  · intro y _ hy
    have hy' : y ≠ br.2 := hy
    simp [hy']
  · intro hnot
    simp at hnot
