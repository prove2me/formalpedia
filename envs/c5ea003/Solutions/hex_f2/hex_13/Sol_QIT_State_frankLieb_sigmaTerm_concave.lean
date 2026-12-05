-- Prove2me | solution 1 for QIT.State.frankLieb_sigmaTerm_concave
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:50:12.842777+00:00
-- url     : https://prove2.me/submissions/cc6b8e86-a2e8-42e8-a67f-2c3b7f593c66

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
import Theorems.hex_48.hex_47.Thm_QIT_epsteinTraceTerm_concave
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement







































/-- The fixed Frank--Lieb weight `H^(-1/2)` is Hermitian. -/
theorem frankLieb_weight_isHermitian
    {H : CMatrix a} (hH : H.PosDef) :
    (CFC.rpow H (-(1 / 2 : ℝ))).IsHermitian :=
  (cMatrix_rpow_posSemidef
    (A := H) (s := -(1 / 2 : ℝ)) hH.posSemidef).isHermitian































/-- The fixed-weight Frank--Lieb trace term is the Epstein trace primitive
with `K = H^(-1/2)`.

This is the source-notation alignment from
`Tr[(H^(-1/2) σ^c H^(-1/2))^(1/c)]` to the reusable Epstein expression
`Tr[(K† σ^c K)^(1/c)]`. -/
theorem frankLieb_sigmaTerm_eq_epsteinTraceTerm
    {H σ : CMatrix a} (hH : H.PosDef) (c : ℝ) :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re =
      epsteinTraceTerm K σ c := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  have hKstar : star K = K := by
    simpa [K] using (frankLieb_weight_isHermitian (a := a) hH).eq
  have hKstar' : star (CFC.rpow H (-(1 / 2 : ℝ))) =
      CFC.rpow H (-(1 / 2 : ℝ)) := by
    simpa [K] using hKstar
  dsimp only [epsteinTraceTerm]
  rw [hKstar']



















































































































































































































































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    {H σ₁ σ₂ : CMatrix a} (hH : H.PosDef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {c t : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    let σt : CMatrix a := cMatrixConvexCombination t σ₁ σ₂
    t * ((CFC.rpow (K * CFC.rpow σ₁ c * K) (1 / c)).trace).re +
        (1 - t) * ((CFC.rpow (K * CFC.rpow σ₂ c * K) (1 / c)).trace).re ≤
      ((CFC.rpow (K * CFC.rpow σt c * K) (1 / c)).trace).re := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  let σt : CMatrix a := cMatrixConvexCombination t σ₁ σ₂
  have hEpstein :
      t * epsteinTraceTerm K σ₁ c + (1 - t) * epsteinTraceTerm K σ₂ c ≤
        epsteinTraceTerm K σt c := by
    simpa [σt] using
      epsteinTraceTerm_concave (a := a) K hσ₁ hσ₂ hc_pos hc_lt_one ht0 ht1
  have h₁ :
      ((CFC.rpow (K * CFC.rpow σ₁ c * K) (1 / c)).trace).re =
        epsteinTraceTerm K σ₁ c := by
    simpa [K] using
      frankLieb_sigmaTerm_eq_epsteinTraceTerm
        (a := a) (H := H) (σ := σ₁) hH c
  have h₂ :
      ((CFC.rpow (K * CFC.rpow σ₂ c * K) (1 / c)).trace).re =
        epsteinTraceTerm K σ₂ c := by
    simpa [K] using
      frankLieb_sigmaTerm_eq_epsteinTraceTerm
        (a := a) (H := H) (σ := σ₂) hH c
  have ht :
      ((CFC.rpow (K * CFC.rpow σt c * K) (1 / c)).trace).re =
        epsteinTraceTerm K σt c := by
    simpa [K] using
      frankLieb_sigmaTerm_eq_epsteinTraceTerm
        (a := a) (H := H) (σ := σt) hH c
  dsimp only
  rw [h₁, h₂, ht]
  exact hEpstein
