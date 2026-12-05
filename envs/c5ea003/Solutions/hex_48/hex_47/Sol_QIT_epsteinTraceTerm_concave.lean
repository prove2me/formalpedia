-- Prove2me | solution 1 for QIT.epsteinTraceTerm_concave
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:36.382634+00:00
-- url     : https://prove2.me/submissions/0bbd26aa-54e0-4aa7-9ad9-de88500667e6

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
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
import Theorems.hex_b3.hex_b5.Thm_QIT_epsteinDualObjective_concave_of_traceTerm
import Theorems.hex_ab.hex_60.Thm_QIT_epsteinDualObjective_eq_epsteinTraceTerm_at_optimizer
import Theorems.hex_fe.hex_c5.Thm_QIT_epsteinDualObjective_le_epsteinTraceTerm
import Theorems.hex_9e.hex_36.Thm_QIT_epsteinDualObjective_traceTerm_concave

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]




















































/-- The inner Epstein matrix `K† σ^c K` is PSD for PSD `σ`. -/
theorem epsteinTraceTerm_inner_posSemidef
    (K : CMatrix a) {σ : CMatrix a} (hσ : σ.PosSemidef) (c : ℝ) :
    (star K * CFC.rpow σ c * K).PosSemidef := by
  have hσc : (CFC.rpow σ c).PosSemidef :=
    cMatrix_rpow_posSemidef (A := σ) (s := c) hσ
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same hσc K

















/-- Concavity of the Epstein--Young dual objective in the two PSD inputs.

This is the first complete Frank--Lieb handoff: the hard first trace term is
provided by `epsteinDualObjective_traceTerm_concave`; the remaining penalty is
affine. -/
theorem epsteinDualObjective_concave
    (K σ₁ σ₂ X₁ X₂ : CMatrix a)
    {c t : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * epsteinDualObjective K σ₁ X₁ c +
        (1 - t) * epsteinDualObjective K σ₂ X₂ c ≤
      epsteinDualObjective K (cMatrixConvexCombination t σ₁ σ₂)
        (cMatrixConvexCombination t X₁ X₂) c := by
  exact
    epsteinDualObjective_concave_of_traceTerm K σ₁ σ₂ X₁ X₂ hc_pos
      (epsteinDualObjective_traceTerm_concave K σ₁ σ₂ X₁ X₂
        hc_pos hc_lt_one hσ₁ hσ₂ hX₁ hX₂ ht0 ht1)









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

theorem solution
    (K : CMatrix a) {σ₁ σ₂ : CMatrix a}
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {c t : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * epsteinTraceTerm K σ₁ c +
        (1 - t) * epsteinTraceTerm K σ₂ c ≤
      epsteinTraceTerm K (cMatrixConvexCombination t σ₁ σ₂) c := by
  let X₁ : CMatrix a := CFC.rpow (star K * CFC.rpow σ₁ c * K) (1 / c)
  let X₂ : CMatrix a := CFC.rpow (star K * CFC.rpow σ₂ c * K) (1 / c)
  let Xt : CMatrix a := cMatrixConvexCombination t X₁ X₂
  have hM₁ : (star K * CFC.rpow σ₁ c * K).PosSemidef :=
    epsteinTraceTerm_inner_posSemidef K hσ₁ c
  have hM₂ : (star K * CFC.rpow σ₂ c * K).PosSemidef :=
    epsteinTraceTerm_inner_posSemidef K hσ₂ c
  have hX₁ : X₁.PosSemidef := by
    simpa [X₁] using
      cMatrix_rpow_posSemidef
        (A := star K * CFC.rpow σ₁ c * K) (s := 1 / c) hM₁
  have hX₂ : X₂.PosSemidef := by
    simpa [X₂] using
      cMatrix_rpow_posSemidef
        (A := star K * CFC.rpow σ₂ c * K) (s := 1 / c) hM₂
  have hσt : (cMatrixConvexCombination t σ₁ σ₂).PosSemidef :=
    cMatrixConvexCombination_posSemidef hσ₁ hσ₂ ht0 ht1
  have hXt : Xt.PosSemidef := by
    simpa [Xt] using cMatrixConvexCombination_posSemidef hX₁ hX₂ ht0 ht1
  have hconc :
      t * epsteinDualObjective K σ₁ X₁ c +
          (1 - t) * epsteinDualObjective K σ₂ X₂ c ≤
        epsteinDualObjective K (cMatrixConvexCombination t σ₁ σ₂) Xt c := by
    simpa [Xt] using
      epsteinDualObjective_concave K σ₁ σ₂ X₁ X₂
        hc_pos hc_lt_one hσ₁ hσ₂ hX₁ hX₂ ht0 ht1
  have heq₁ :
      epsteinDualObjective K σ₁ X₁ c = epsteinTraceTerm K σ₁ c := by
    simpa [X₁] using
      epsteinDualObjective_eq_epsteinTraceTerm_at_optimizer
        K hσ₁ hc_pos hc_lt_one
  have heq₂ :
      epsteinDualObjective K σ₂ X₂ c = epsteinTraceTerm K σ₂ c := by
    simpa [X₂] using
      epsteinDualObjective_eq_epsteinTraceTerm_at_optimizer
        K hσ₂ hc_pos hc_lt_one
  have hupper :
      epsteinDualObjective K (cMatrixConvexCombination t σ₁ σ₂) Xt c ≤
        epsteinTraceTerm K (cMatrixConvexCombination t σ₁ σ₂) c :=
    epsteinDualObjective_le_epsteinTraceTerm K hσt hXt hc_pos hc_lt_one
  rw [heq₁, heq₂] at hconc
  exact hconc.trans hupper
