-- Prove2me | solution 1 for QIT.State.sandwichedRenyiReferenceInner_one_add_tendsto_state_matrix_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:31.425723+00:00
-- url     : https://prove2.me/submissions/08a4c33e-56b6-4e35-aa5c-002f29dec67b

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_8e.hex_c9.Thm_QIT_State_cMatrix_rpow_inv_tendsto_one_right_posDef
import Theorems.hex_8a.hex_81.Thm_QIT_cMatrix_rpow_nonsing_inv_eq_rpow_neg

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/













/-!
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/



open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

open QIT

universe u v





open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun p : Real => sandwichedRenyiReferenceInner rho sigma (1 + p))
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds rho.matrix) := by
  let l : Filter Real := nhdsWithin (0 : Real) (Set.Ioi 0)
  let q : Real -> Real := fun p => p / (2 * (1 + p))
  have hidWithin : Filter.Tendsto (fun p : Real => p) l l := tendsto_id
  have hid : Filter.Tendsto (fun p : Real => p) l (nhds 0) := by
    exact (tendsto_nhdsWithin_iff.mp hidWithin).1
  have hq_nhds : Filter.Tendsto q l (nhds 0) := by
    have hcont : ContinuousAt (fun p : Real => p / (2 * (1 + p))) 0 := by
      exact continuousAt_id.div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (by norm_num)
    simpa [q] using hcont.tendsto.comp hid
  have hq_pos : ∀ᶠ p in l, q p ∈ Set.Ioi (0 : Real) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 < p := by simpa using hp
    have hden : 0 < 2 * (1 + p) := by
      exact mul_pos (by norm_num) (by linarith)
    dsimp [q]
    exact div_pos hp0 hden
  have hq_tendsto :
      Filter.Tendsto q l (nhdsWithin (0 : Real) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_nhds, hq_pos⟩
  have hpowInv :
      Filter.Tendsto (fun p : Real => CFC.rpow (sigma⁻¹) (q p))
        l (nhds (1 : CMatrix a)) :=
    (cMatrix_rpow_inv_tendsto_one_right_posDef hSigma).comp hq_tendsto
  have hpow :
      Filter.Tendsto
        (fun p : Real => CFC.rpow sigma ((1 - (1 + p)) / (2 * (1 + p))))
        l (nhds (1 : CMatrix a)) := by
    refine hpowInv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 < p := by simpa using hp
    have halpha_ne : 1 + p ≠ 0 := by linarith
    have hs : (1 - (1 + p)) / (2 * (1 + p)) = -q p := by
      dsimp [q]
      field_simp [halpha_ne]
      ring
    rw [hs, ← cMatrix_rpow_nonsing_inv_eq_rpow_neg hSigma (q p)]
  have hleft :
      Filter.Tendsto
        (fun p : Real =>
          CFC.rpow sigma ((1 - (1 + p)) / (2 * (1 + p))) * rho.matrix)
        l (nhds ((1 : CMatrix a) * rho.matrix)) :=
    hpow.mul (tendsto_const_nhds (x := rho.matrix))
  have hinner :
      Filter.Tendsto
        (fun p : Real =>
          (CFC.rpow sigma ((1 - (1 + p)) / (2 * (1 + p))) * rho.matrix) *
            CFC.rpow sigma ((1 - (1 + p)) / (2 * (1 + p))))
        l (nhds (((1 : CMatrix a) * rho.matrix) * (1 : CMatrix a))) :=
    hleft.mul hpow
  simpa [sandwichedRenyiReferenceInner, Matrix.one_mul, Matrix.mul_one] using hinner
