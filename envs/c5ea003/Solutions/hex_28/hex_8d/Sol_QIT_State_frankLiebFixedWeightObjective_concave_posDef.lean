-- Prove2me | solution 1 for QIT.State.frankLiebFixedWeightObjective_concave_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:50:53.919305+00:00
-- url     : https://prove2.me/submissions/adc9fac6-f562-468e-ac41-4e432fa93ed4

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
import Theorems.hex_61.hex_fd.Thm_Matrix_PosDef_convexCombination
import Theorems.hex_f2.hex_13.Thm_QIT_State_frankLieb_sigmaTerm_concave
import Theorems.hex_75.hex_a1.Thm_QIT_State_sandwichedRenyiQ_scalarTerm_concave_lowAlpha
import Theorems.hex_13.hex_71.Thm_QIT_cMatrix_rpow_posDef_of_posDef
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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






















omit [Fintype a] [DecidableEq a] in
/-- The local complex-scalar matrix convex-combination notation agrees with
the ambient real vector-space convex combination. -/
theorem cMatrixConvexCombination_eq_real_smul
    (t : ℝ) (A B : CMatrix a) :
    cMatrixConvexCombination t A B = t • A + (1 - t) • B := by
  ext i j
  simp [cMatrixConvexCombination]















omit [DecidableEq a] in
/-- The real trace of a binary complex-matrix convex combination is the same
binary convex combination of the real traces. -/
theorem cMatrixConvexCombination_trace_re
    (t : ℝ) (A B : CMatrix a) :
    ((cMatrixConvexCombination t A B).trace).re =
      t * A.trace.re + (1 - t) * B.trace.re := by
  simp [cMatrixConvexCombination, Matrix.trace_add, Matrix.trace_smul,
    Complex.mul_re]









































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

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement















































theorem frankLieb_sigmaTerm_inner_posDef
    {H σ : CMatrix a} (hH : H.PosDef) (hσ : σ.PosDef) (c : ℝ) :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    (K * CFC.rpow σ c * K).PosDef := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  have hK : K.PosDef := by
    simpa [K] using cMatrix_rpow_posDef_of_posDef hH (-(1 / 2 : ℝ))
  have hKstar : star K = K := hK.isHermitian.eq
  have hσc : (CFC.rpow σ c).PosDef := cMatrix_rpow_posDef_of_posDef hσ c
  have hconj : (K * CFC.rpow σ c * star K).PosDef := by
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hK.isUnit]
    exact hσc
  rwa [hKstar] at hconj

theorem frankLieb_sigmaTerm_pos
    [Nonempty a] {H σ : CMatrix a} (hH : H.PosDef) (hσ : σ.PosDef) (c : ℝ) :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    0 < ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  have hinner : (K * CFC.rpow σ c * K).PosDef := by
    simpa [K] using frankLieb_sigmaTerm_inner_posDef
      (a := a) (H := H) (σ := σ) hH hσ c
  have hpow :
      (CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).PosDef :=
    cMatrix_rpow_posDef_of_posDef hinner (1 / c)
  exact (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hpow)).1









































































































































































































































































end State

end

end QIT

end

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
    [Nonempty a] {H ρ₁ ρ₂ σ₁ σ₂ : CMatrix a}
    (hH : H.PosDef)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {α c t : ℝ} (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hc_pos : 0 < c) (hc_lt_one : c < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * frankLiebFixedWeightObjective ρ₁ σ₁ H α c +
        (1 - t) * frankLiebFixedWeightObjective ρ₂ σ₂ H α c ≤
      frankLiebFixedWeightObjective
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂) H α c := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  let ρt : CMatrix a := cMatrixConvexCombination t ρ₁ ρ₂
  let σt : CMatrix a := cMatrixConvexCombination t σ₁ σ₂
  let x₁ : ℝ := ((ρ₁ * H).trace).re
  let x₂ : ℝ := ((ρ₂ * H).trace).re
  let xt : ℝ := ((ρt * H).trace).re
  let y₁ : ℝ := ((CFC.rpow (K * CFC.rpow σ₁ c * K) (1 / c)).trace).re
  let y₂ : ℝ := ((CFC.rpow (K * CFC.rpow σ₂ c * K) (1 / c)).trace).re
  let yt : ℝ := ((CFC.rpow (K * CFC.rpow σt c * K) (1 / c)).trace).re
  have hx₁ : 0 ≤ x₁ := by
    simpa [x₁] using cMatrix_trace_mul_posSemidef_re_nonneg hρ₁ hH.posSemidef
  have hx₂ : 0 ≤ x₂ := by
    simpa [x₂] using cMatrix_trace_mul_posSemidef_re_nonneg hρ₂ hH.posSemidef
  have hy₁ : 0 < y₁ := by
    simpa [y₁, K] using frankLieb_sigmaTerm_pos
      (a := a) (H := H) (σ := σ₁) hH hσ₁ c
  have hy₂ : 0 < y₂ := by
    simpa [y₂, K] using frankLieb_sigmaTerm_pos
      (a := a) (H := H) (σ := σ₂) hH hσ₂ c
  have hσt_pos : σt.PosDef := by
    have hconv : (t • σ₁ + (1 - t) • σ₂).PosDef :=
      Matrix.PosDef.convexCombination hσ₁ hσ₂ ht0 ht1
    simpa [σt, cMatrixConvexCombination_eq_real_smul] using hconv
  have hyt_pos : 0 < yt := by
    simpa [yt, K, σt] using frankLieb_sigmaTerm_pos
      (a := a) (H := H) (σ := σt) hH hσt_pos c
  have hxt :
      xt = t * x₁ + (1 - t) * x₂ := by
    have hmul :
        ρt * H = cMatrixConvexCombination t (ρ₁ * H) (ρ₂ * H) := by
      calc
        ρt * H = (cMatrixConvexCombination t ρ₁ ρ₂) * H := rfl
        _ = (t • ρ₁ + (1 - t) • ρ₂) * H := by
          rw [cMatrixConvexCombination_eq_real_smul]
        _ = t • (ρ₁ * H) + (1 - t) • (ρ₂ * H) := by
          simp [Matrix.add_mul]
        _ = cMatrixConvexCombination t (ρ₁ * H) (ρ₂ * H) := by
          rw [cMatrixConvexCombination_eq_real_smul]
    change ((ρt * H).trace).re = t * x₁ + (1 - t) * x₂
    rw [hmul]
    simpa [x₁, x₂] using cMatrixConvexCombination_trace_re t (ρ₁ * H) (ρ₂ * H)
  have hy_conc :
      t * y₁ + (1 - t) * y₂ ≤ yt := by
    simpa [y₁, y₂, yt, K, σt] using
      frankLieb_sigmaTerm_concave
        (a := a) (H := H) (σ₁ := σ₁) (σ₂ := σ₂)
        hH hσ₁.posSemidef hσ₂.posSemidef hc_pos hc_lt_one ht0 ht1
  have hybar_pos : 0 < t * y₁ + (1 - t) * y₂ := by
    have hymin : 0 < min y₁ y₂ := lt_min hy₁ hy₂
    have hle :
        min y₁ y₂ * (t + (1 - t)) ≤ t * y₁ + (1 - t) * y₂ := by
      have hle₁ :
          min y₁ y₂ * t ≤ t * y₁ := by
        calc
          min y₁ y₂ * t = t * min y₁ y₂ := by ring
          _ ≤ t * y₁ := mul_le_mul_of_nonneg_left (min_le_left y₁ y₂) ht0
      have hle₂ :
          min y₁ y₂ * (1 - t) ≤ (1 - t) * y₂ := by
        calc
          min y₁ y₂ * (1 - t) = (1 - t) * min y₁ y₂ := by ring
          _ ≤ (1 - t) * y₂ :=
              mul_le_mul_of_nonneg_left (min_le_right y₁ y₂) (sub_nonneg.mpr ht1)
      calc
        min y₁ y₂ * (t + (1 - t)) =
            min y₁ y₂ * t + min y₁ y₂ * (1 - t) := by ring
        _ ≤ t * y₁ + (1 - t) * y₂ := add_le_add hle₁ hle₂
    have hpos : 0 < min y₁ y₂ * (t + (1 - t)) := by
      rw [show t + (1 - t) = (1 : ℝ) by ring, mul_one]
      exact hymin
    exact lt_of_lt_of_le hpos hle
  have hscalar :
      t * (x₁ ^ α * y₁ ^ (1 - α)) +
          (1 - t) * (x₂ ^ α * y₂ ^ (1 - α)) ≤
        (t * x₁ + (1 - t) * x₂) ^ α *
          (t * y₁ + (1 - t) * y₂) ^ (1 - α) :=
    sandwichedRenyiQ_scalarTerm_concave_lowAlpha
      hx₁ hx₂ hy₁ hy₂ hα_nonneg hα_le_one ht0 ht1
  have hxbar_nonneg : 0 ≤ t * x₁ + (1 - t) * x₂ :=
    add_nonneg (mul_nonneg ht0 hx₁) (mul_nonneg (sub_nonneg.mpr ht1) hx₂)
  have hyleft_nonneg : 0 ≤ t * y₁ + (1 - t) * y₂ := le_of_lt hybar_pos
  have hpow_y :
      (t * y₁ + (1 - t) * y₂) ^ (1 - α) ≤ yt ^ (1 - α) :=
    Real.rpow_le_rpow hyleft_nonneg hy_conc (sub_nonneg.mpr hα_le_one)
  have hxpow_nonneg : 0 ≤ (t * x₁ + (1 - t) * x₂) ^ α :=
    Real.rpow_nonneg hxbar_nonneg α
  have hmono :
      (t * x₁ + (1 - t) * x₂) ^ α *
          (t * y₁ + (1 - t) * y₂) ^ (1 - α) ≤
        (t * x₁ + (1 - t) * x₂) ^ α * yt ^ (1 - α) :=
    mul_le_mul_of_nonneg_left hpow_y hxpow_nonneg
  calc
    t * frankLiebFixedWeightObjective ρ₁ σ₁ H α c +
        (1 - t) * frankLiebFixedWeightObjective ρ₂ σ₂ H α c =
        t * (x₁ ^ α * y₁ ^ (1 - α)) +
          (1 - t) * (x₂ ^ α * y₂ ^ (1 - α)) := by
          simp [frankLiebFixedWeightObjective, x₁, x₂, y₁, y₂, K]
    _ ≤ (t * x₁ + (1 - t) * x₂) ^ α *
          (t * y₁ + (1 - t) * y₂) ^ (1 - α) := hscalar
    _ ≤ (t * x₁ + (1 - t) * x₂) ^ α * yt ^ (1 - α) := hmono
    _ = xt ^ α * yt ^ (1 - α) := by
          rw [hxt]
    _ = frankLiebFixedWeightObjective ρt σt H α c := by
          simp [frankLiebFixedWeightObjective, xt, yt, K]
