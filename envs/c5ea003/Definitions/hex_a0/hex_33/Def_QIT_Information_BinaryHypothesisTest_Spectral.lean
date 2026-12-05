-- Prove2me | Definitions.hex_a0.hex_33.Def_QIT_Information_BinaryHypothesisTest_Spectral
-- name    : QIT_Information_BinaryHypothesisTest_Spectral
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:05:32.825483+00:00
-- url     : https://prove2.me/theorems/a03337fd-250d-5e20-87d3-070ca7575206
-- title:
--   Binary hypothesis test spectral API: Nussbaum-Szkola bridge
-- statement:
--   This module contains the spectral weight of a quantum state and the
--   Nussbaum-Szkola construction that reduces the quantum Chernoff coefficient to
--   its classical counterpart.  The API lives at information layer L2 because its
--   consumers (RenyiLimit and MutualInformationDPI) are L2, while QIT/Classical is
--   reserved for classical-state infrastructure.  These declarations were relocated
--   from QIT/HypothesisTesting/ChernoffSupport.lean as part of the L3-to-L2 layering cleanup.
--
--   Spectral probability weight of a state eigenvector. Spectral weights of a density state sum to one. Product eigenbasis unitary for the product of the two marginals of a bipartite state.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/BinaryHypothesisTest/Spectral.lean

import Definitions.hex_da.hex_7e.Def_QIT_Information_BinaryHypothesisTest_Classical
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
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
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
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Definitions.hex_6e.hex_0d.Def_QIT_States_PosSqrtOrder
import Mathlib.Analysis.Convex.Basic
import Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Definitions.hex_b8.hex_cd.Def_QIT_Information_Renyi_Renyi
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Binary hypothesis test spectral API: Nussbaum-Szkola bridge

This module contains the spectral weight of a quantum state and the
Nussbaum-Szkola construction that reduces the quantum Chernoff coefficient to
its classical counterpart.  The API lives at information layer L2 because its
consumers (RenyiLimit and MutualInformationDPI) are L2, while QIT/Classical is
reserved for classical-state infrastructure.  These declarations were relocated
from QIT/HypothesisTesting/ChernoffSupport.lean as part of the L3-to-L2 layering cleanup.
-/


namespace QIT

universe u v

noncomputable section

open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter Matrix Polynomial

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace BinaryHypothesisTest

/-- Spectral probability weight of a state eigenvector. -/
def stateSpectralWeight (rho : State a) (x : a) : ℝ≥0 :=
  ⟨rho.pos.isHermitian.eigenvalues x, rho.pos.eigenvalues_nonneg x⟩

/-- Spectral weights of a density state sum to one. -/
theorem stateSpectralWeight_sum (rho : State a) :
    ∑ x : a, stateSpectralWeight rho x = 1 := by
  apply NNReal.eq
  apply Complex.ofReal_injective
  have htrace :
      (∑ x : a, ((rho.pos.isHermitian.eigenvalues x : ℝ) : ℂ)) = 1 := by
    exact rho.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans rho.trace_eq_one
  simpa [stateSpectralWeight] using htrace







































/-- Product eigenbasis unitary for the product of the two marginals of a
bipartite state. -/
def productMarginalEigenvectorUnitary
    (rhoAB : State (Prod a b)) : Matrix.unitaryGroup (Prod a b) ℂ :=
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
    Matrix.kronecker_mem_unitary UA.2 UB.2⟩

/-- Transition from the eigenbasis of `rhoAB` to the product eigenbasis of its
marginals. -/
def productMarginalNussbaumSzkolaTransitionUnitary
    (rhoAB : State (Prod a b)) : Matrix.unitaryGroup (Prod a b) ℂ :=
  rhoAB.pos.isHermitian.eigenvectorUnitary⁻¹ *
    productMarginalEigenvectorUnitary rhoAB

/-- Product-marginal Nussbaum--Szkola overlap
`|<rhoAB_x|rhoA_i tensor rhoB_j>|^2`. -/
def productMarginalNussbaumSzkolaOverlap
    (rhoAB : State (Prod a b)) (x y : Prod a b) : NNReal :=
  ⟨Complex.normSq
    ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB : CMatrix (Prod a b)) x y),
    Complex.normSq_nonneg _⟩

theorem productMarginalNussbaumSzkolaOverlap_row_sum
    (rhoAB : State (Prod a b)) (x : Prod a b) :
    ∑ y : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y = 1 := by
  apply NNReal.eq
  simpa [productMarginalNussbaumSzkolaOverlap] using
    unitary_row_normSq_sum
      (productMarginalNussbaumSzkolaTransitionUnitary rhoAB) x

theorem productMarginalNussbaumSzkolaOverlap_col_sum
    (rhoAB : State (Prod a b)) (y : Prod a b) :
    ∑ x : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y = 1 := by
  apply NNReal.eq
  simpa [productMarginalNussbaumSzkolaOverlap] using
    unitary_col_normSq_sum
      (productMarginalNussbaumSzkolaTransitionUnitary rhoAB) y

/-- Spectral weights of a product of the two marginals, expressed in the
explicit product marginal eigenbasis. -/
def productMarginalSpectralWeight
    (rhoAB : State (Prod a b)) (y : Prod a b) : NNReal :=
  stateSpectralWeight rhoAB.marginalA y.1 *
    stateSpectralWeight rhoAB.marginalB y.2

theorem productMarginalSpectralWeight_sum
    (rhoAB : State (Prod a b)) :
    ∑ y : Prod a b, productMarginalSpectralWeight rhoAB y = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : a, ∑ y : b,
        stateSpectralWeight rhoAB.marginalA x *
          stateSpectralWeight rhoAB.marginalB y)
        =
      ∑ x : a, stateSpectralWeight rhoAB.marginalA x *
        (∑ y : b, stateSpectralWeight rhoAB.marginalB y) := by
        simp [Finset.mul_sum]
    _ = ∑ x : a, stateSpectralWeight rhoAB.marginalA x := by
        simp [stateSpectralWeight_sum]
    _ = 1 := stateSpectralWeight_sum rhoAB.marginalA



/-- Product-marginal Nussbaum--Szkola model.  Its second spectral basis is the
explicit tensor-product eigenbasis of `rhoAB.marginalA.prod rhoAB.marginalB`,
so the endpoint KL can be identified directly with entropy-form mutual
information. -/
def productMarginalNussbaumSzkolaModel
    (rhoAB : State (Prod a b)) :
    ClassicalBinaryModel ((Prod a b) × (Prod a b)) where
  p xy :=
    stateSpectralWeight rhoAB xy.1 *
      productMarginalNussbaumSzkolaOverlap rhoAB xy.1 xy.2
  q xy :=
    productMarginalSpectralWeight rhoAB xy.2 *
      productMarginalNussbaumSzkolaOverlap rhoAB xy.1 xy.2
  p_sum := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Prod a b, ∑ y : Prod a b,
          stateSpectralWeight rhoAB x *
            productMarginalNussbaumSzkolaOverlap rhoAB x y)
          =
        ∑ x : Prod a b, stateSpectralWeight rhoAB x *
          (∑ y : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y) := by
          simp [Finset.mul_sum]
      _ = ∑ x : Prod a b, stateSpectralWeight rhoAB x := by
          simp [productMarginalNussbaumSzkolaOverlap_row_sum]
      _ = 1 := stateSpectralWeight_sum rhoAB
  q_sum := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Prod a b, ∑ y : Prod a b,
          productMarginalSpectralWeight rhoAB y *
            productMarginalNussbaumSzkolaOverlap rhoAB x y)
          =
        ∑ y : Prod a b, ∑ x : Prod a b,
          productMarginalSpectralWeight rhoAB y *
            productMarginalNussbaumSzkolaOverlap rhoAB x y := by
          rw [Finset.sum_comm]
      _ =
        ∑ y : Prod a b, productMarginalSpectralWeight rhoAB y *
          (∑ x : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y) := by
          simp [Finset.mul_sum]
      _ = ∑ y : Prod a b, productMarginalSpectralWeight rhoAB y := by
          simp [productMarginalNussbaumSzkolaOverlap_col_sum]
      _ = 1 := productMarginalSpectralWeight_sum rhoAB











end BinaryHypothesisTest

namespace State







end State

end

end QIT


