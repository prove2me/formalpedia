-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_scalarTerm_concave_lowAlpha
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:44:47.396958+00:00
-- url     : https://prove2.me/submissions/35c999a4-d139-441b-8040-4b6a18b86af7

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
import Theorems.hex_fe.hex_bc.Thm_QIT_real_classical_renyi_weighted_power_term_ge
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

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

omit [Fintype a] [DecidableEq a] in

theorem solution
    {p₁ p₂ q₁ q₂ α t : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (p₁ ^ α * q₁ ^ (1 - α)) +
        (1 - t) * (p₂ ^ α * q₂ ^ (1 - α)) ≤
      (t * p₁ + (1 - t) * p₂) ^ α *
        (t * q₁ + (1 - t) * q₂) ^ (1 - α) := by
  let p : Bool → ℝ := fun b => cond b p₁ p₂
  let q : Bool → ℝ := fun b => cond b q₁ q₂
  let w : Bool → ℝ := fun b => cond b t (1 - t)
  have hp : ∀ b, 0 ≤ p b := by
    intro b
    cases b <;> simp [p, hp₁, hp₂]
  have hq : ∀ b, 0 < q b := by
    intro b
    cases b <;> simp [q, hq₁, hq₂]
  have hw : ∀ b, 0 ≤ w b := by
    intro b
    cases b
    · simpa [w] using sub_nonneg.mpr ht1
    · simpa [w] using ht0
  have hQ_pos : 0 < ∑ b, q b * w b := by
    have hterm_true : 0 < q true * w true + q false * w false := by
      have hsumw : w true + w false = 1 := by simp [w]
      have hqmin : 0 < min q₁ q₂ := lt_min hq₁ hq₂
      have hge :
          min q₁ q₂ * (w true + w false) ≤ q true * w true + q false * w false := by
        have hle_true : min q₁ q₂ * w true ≤ q true * w true :=
          mul_le_mul_of_nonneg_right (min_le_left q₁ q₂) (hw true)
        have hle_false : min q₁ q₂ * w false ≤ q false * w false :=
          mul_le_mul_of_nonneg_right (min_le_right q₁ q₂) (hw false)
        calc
          min q₁ q₂ * (w true + w false) =
              min q₁ q₂ * w true + min q₁ q₂ * w false := by ring
          _ ≤ q true * w true + q false * w false := add_le_add hle_true hle_false
      have hpos : 0 < min q₁ q₂ * (w true + w false) := by
        rw [hsumw, mul_one]
        exact hqmin
      exact lt_of_lt_of_le hpos hge
    simpa [Fintype.sum_bool, q, w, add_comm, add_left_comm, add_assoc] using hterm_true
  have hraw :=
    real_classical_renyi_weighted_power_term_ge
      (ι := Bool) (p := p) (q := q) (t := w)
      hα_nonneg hα_le_one hp hq hw hQ_pos
  simpa [p, q, w, Fintype.sum_bool, mul_comm, mul_left_comm, mul_assoc,
    add_comm, add_left_comm, add_assoc] using hraw
