-- Prove2me | solution 1 for QIT.MatrixMap.kron_idChannel_left_apply_slice
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:08.861196+00:00
-- url     : https://prove2.me/submissions/82f3601b-0c63-4857-b46d-a3dbf76a23e2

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

theorem solution {c : Type w} {d : Type x}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap c d) (X : CMatrix (Prod a c)) (ad ad' : Prod a d) :
    MatrixMap.kron (Channel.idChannel a).map Φ X ad ad' =
      Φ (fun j j' => X (ad.1, j) (ad'.1, j')) ad.2 ad'.2 := by
  classical
  rw [map_eq_sum_single (MatrixMap.kron (Channel.idChannel a).map Φ) X]
  rw [map_eq_sum_single Φ (fun j j' => X (ad.1, j) (ad'.1, j'))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ ac : Prod a c, ∑ ac' : Prod a c,
      (X ac ac' •
        (MatrixMap.kron (Channel.idChannel a).map Φ
          (Matrix.single ac ac' (1 : Complex)))) ad ad') =
      ∑ ac : Prod a c, ∑ ac' : Prod a c,
        X ac ac' *
          ((if ac.1 = ad.1 ∧ ac'.1 = ad'.1 then (1 : Complex) else 0) *
            (Φ (Matrix.single ac.2 ac'.2 (1 : Complex)) ad.2 ad'.2)) := by
        refine Finset.sum_congr rfl fun ac _ => ?_
        refine Finset.sum_congr rfl fun ac' _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [single_prod_eq_kronecker_single]
        rw [MatrixMap.kron_apply_kronecker]
        simp [Channel.idChannel, MatrixMap.ofKraus, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Matrix.single]
    _ = ∑ j : c, ∑ j' : c,
        X (ad.1, j) (ad'.1, j') *
          (Φ (Matrix.single j j' (1 : Complex)) ad.2 ad'.2) := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ad.1]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ad'.1]
          · simp
          · intro i' _ hi'
            apply Finset.sum_eq_zero
            intro j' _
            have hne : i' ≠ ad'.1 := hi'
            simp [hne]
          · intro hnot
            simp at hnot
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_eq_zero
          intro i' _
          apply Finset.sum_eq_zero
          intro j' _
          have hne : i ≠ ad.1 := hi
          simp [hne]
        · intro hnot
          simp at hnot
    _ = ∑ j : c, ∑ j' : c,
        (X (ad.1, j) (ad'.1, j') •
          Φ (Matrix.single j j' (1 : Complex))) ad.2 ad'.2 := by
        simp [Matrix.smul_apply]
