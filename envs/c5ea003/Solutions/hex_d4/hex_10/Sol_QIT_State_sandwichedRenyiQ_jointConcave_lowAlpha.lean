-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_jointConcave_lowAlpha
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:53:05.870041+00:00
-- url     : https://prove2.me/submissions/9b8fed30-9f5e-4ca2-86e7-ee7bf324763f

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
import Theorems.hex_89.hex_5d.Thm_QIT_State_sandwichedRenyiQ_jointConcave_lowAlpha_posDef
import Theorems.hex_67.hex_d7.Thm_QIT_State_sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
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
































omit [Fintype a] in
/-- PSD identity regularization is PSD for every real parameter. -/
theorem cMatrixPSDRegularization_posSemidef
    {A : CMatrix a} (hA : A.PosSemidef) (ε : ℝ) :
    (cMatrixPSDRegularization A ε).PosSemidef := by
  exact cMatrix_posSemidef_add_nonneg_smul_one_posSemidef hA
    (show 0 ≤ max ε 0 from le_max_right ε 0)

omit [Fintype a] in
/-- PSD identity regularization is positive definite for positive parameter. -/
theorem cMatrixPSDRegularization_posDef_of_pos
    {A : CMatrix a} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (cMatrixPSDRegularization A ε).PosDef := by
  have hmax : max ε 0 = ε := max_eq_left hε.le
  simpa [cMatrixPSDRegularization, hmax] using
    State.cMatrix_posSemidef_add_pos_smul_one_posDef hA hε

omit [Fintype a] in
/-- PSD identity regularization tends back to the original matrix as
`ε → 0+`. -/
theorem cMatrixPSDRegularization_tendsto_zero (A : CMatrix a) :
    Filter.Tendsto (fun ε : ℝ => cMatrixPSDRegularization A ε)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds A) := by
  have hcont : Continuous fun ε : ℝ => cMatrixPSDRegularization A ε := by
    unfold cMatrixPSDRegularization
    fun_prop
  simpa [cMatrixPSDRegularization] using
    (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))).tendsto











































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
    [Nonempty a] {ρ₁ ρ₂ σ₁ σ₂ : CMatrix a}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {α t : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁ α +
        (1 - t) * sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂ α ≤
      sandwichedRenyiQ
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂)
        (sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1)
        (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁ hσ₂ ht0 ht1)
        α := by
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let ρ₁ε : ℝ → CMatrix a := fun ε => cMatrixPSDRegularization ρ₁ ε
  let ρ₂ε : ℝ → CMatrix a := fun ε => cMatrixPSDRegularization ρ₂ ε
  let σ₁ε : ℝ → CMatrix a := fun ε => cMatrixPSDRegularization σ₁ ε
  let σ₂ε : ℝ → CMatrix a := fun ε => cMatrixPSDRegularization σ₂ ε
  let ρt : CMatrix a := cMatrixConvexCombination t ρ₁ ρ₂
  let σt : CMatrix a := cMatrixConvexCombination t σ₁ σ₂
  let ρtε : ℝ → CMatrix a :=
    fun ε => cMatrixConvexCombination t (ρ₁ε ε) (ρ₂ε ε)
  let σtε : ℝ → CMatrix a :=
    fun ε => cMatrixConvexCombination t (σ₁ε ε) (σ₂ε ε)
  have hα_pos : 0 < α := by linarith
  have hs_pos : 0 < (1 - α) / (2 * α) := by
    exact div_pos (sub_pos.mpr hα_lt_one) (mul_pos (by norm_num) hα_pos)
  have hρ₁ε_psd : ∀ ε, (ρ₁ε ε).PosSemidef := by
    intro ε
    exact cMatrixPSDRegularization_posSemidef hρ₁ ε
  have hρ₂ε_psd : ∀ ε, (ρ₂ε ε).PosSemidef := by
    intro ε
    exact cMatrixPSDRegularization_posSemidef hρ₂ ε
  have hσ₁ε_psd : ∀ ε, (σ₁ε ε).PosSemidef := by
    intro ε
    exact cMatrixPSDRegularization_posSemidef hσ₁ ε
  have hσ₂ε_psd : ∀ ε, (σ₂ε ε).PosSemidef := by
    intro ε
    exact cMatrixPSDRegularization_posSemidef hσ₂ ε
  have hρt_psd : ρt.PosSemidef := by
    simpa [ρt] using sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1
  have hσt_psd : σt.PosSemidef := by
    simpa [σt] using sandwichedRenyiQ_sigma_mix_posSemidef hσ₁ hσ₂ ht0 ht1
  have hρtε_psd : ∀ ε, (ρtε ε).PosSemidef := by
    intro ε
    exact cMatrixConvexCombination_posSemidef
      (hρ₁ε_psd ε) (hρ₂ε_psd ε) ht0 ht1
  have hσtε_psd : ∀ ε, (σtε ε).PosSemidef := by
    intro ε
    exact cMatrixConvexCombination_posSemidef
      (hσ₁ε_psd ε) (hσ₂ε_psd ε) ht0 ht1
  have hρ₁ε_tend : Filter.Tendsto ρ₁ε l (nhds ρ₁) := by
    simpa [ρ₁ε, l] using cMatrixPSDRegularization_tendsto_zero ρ₁
  have hρ₂ε_tend : Filter.Tendsto ρ₂ε l (nhds ρ₂) := by
    simpa [ρ₂ε, l] using cMatrixPSDRegularization_tendsto_zero ρ₂
  have hσ₁ε_tend : Filter.Tendsto σ₁ε l (nhds σ₁) := by
    simpa [σ₁ε, l] using cMatrixPSDRegularization_tendsto_zero σ₁
  have hσ₂ε_tend : Filter.Tendsto σ₂ε l (nhds σ₂) := by
    simpa [σ₂ε, l] using cMatrixPSDRegularization_tendsto_zero σ₂
  have hρtε_tend : Filter.Tendsto ρtε l (nhds ρt) := by
    have htend :
        Filter.Tendsto
          (fun ε => ((t : ℂ) • ρ₁ε ε) +
            (((1 - t : ℝ) : ℂ) • ρ₂ε ε))
          l
          (nhds (((t : ℂ) • ρ₁) + (((1 - t : ℝ) : ℂ) • ρ₂))) :=
      (hρ₁ε_tend.const_smul (t : ℂ)).add
        (hρ₂ε_tend.const_smul (((1 - t : ℝ) : ℂ)))
    simpa [ρtε, ρt, cMatrixConvexCombination] using htend
  have hσtε_tend : Filter.Tendsto σtε l (nhds σt) := by
    have htend :
        Filter.Tendsto
          (fun ε => ((t : ℂ) • σ₁ε ε) +
            (((1 - t : ℝ) : ℂ) • σ₂ε ε))
          l
          (nhds (((t : ℂ) • σ₁) + (((1 - t : ℝ) : ℂ) • σ₂))) :=
      (hσ₁ε_tend.const_smul (t : ℂ)).add
        (hσ₂ε_tend.const_smul (((1 - t : ℝ) : ℂ)))
    simpa [σtε, σt, cMatrixConvexCombination] using htend
  have hQ₁_tend :
      Filter.Tendsto
        (fun ε => sandwichedRenyiQ (ρ₁ε ε) (σ₁ε ε)
          (hρ₁ε_psd ε) (hσ₁ε_psd ε) α)
        l (nhds (sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁ α)) :=
    sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
      hα_pos hs_pos hρ₁ε_tend hσ₁ε_tend
      hρ₁ε_psd hσ₁ε_psd hρ₁ hσ₁
  have hQ₂_tend :
      Filter.Tendsto
        (fun ε => sandwichedRenyiQ (ρ₂ε ε) (σ₂ε ε)
          (hρ₂ε_psd ε) (hσ₂ε_psd ε) α)
        l (nhds (sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂ α)) :=
    sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
      hα_pos hs_pos hρ₂ε_tend hσ₂ε_tend
      hρ₂ε_psd hσ₂ε_psd hρ₂ hσ₂
  have hQt_tend :
      Filter.Tendsto
        (fun ε => sandwichedRenyiQ (ρtε ε) (σtε ε)
          (hρtε_psd ε) (hσtε_psd ε) α)
        l (nhds (sandwichedRenyiQ ρt σt hρt_psd hσt_psd α)) :=
    sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
      hα_pos hs_pos hρtε_tend hσtε_tend
      hρtε_psd hσtε_psd hρt_psd hσt_psd
  have hleft :
      Filter.Tendsto
        (fun ε =>
          t * sandwichedRenyiQ (ρ₁ε ε) (σ₁ε ε)
              (hρ₁ε_psd ε) (hσ₁ε_psd ε) α +
            (1 - t) * sandwichedRenyiQ (ρ₂ε ε) (σ₂ε ε)
              (hρ₂ε_psd ε) (hσ₂ε_psd ε) α)
        l
        (nhds
          (t * sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁ α +
            (1 - t) * sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂ α)) :=
    (hQ₁_tend.const_mul t).add (hQ₂_tend.const_mul (1 - t))
  have hineq_eventual :
      (fun ε =>
          t * sandwichedRenyiQ (ρ₁ε ε) (σ₁ε ε)
              (hρ₁ε_psd ε) (hσ₁ε_psd ε) α +
            (1 - t) * sandwichedRenyiQ (ρ₂ε ε) (σ₂ε ε)
              (hρ₂ε_psd ε) (hσ₂ε_psd ε) α)
        ≤ᶠ[l]
      (fun ε => sandwichedRenyiQ (ρtε ε) (σtε ε)
          (hρtε_psd ε) (hσtε_psd ε) α) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hρ₁ε_pd : (ρ₁ε ε).PosDef := by
      simpa [ρ₁ε] using cMatrixPSDRegularization_posDef_of_pos hρ₁ hε
    have hρ₂ε_pd : (ρ₂ε ε).PosDef := by
      simpa [ρ₂ε] using cMatrixPSDRegularization_posDef_of_pos hρ₂ hε
    have hσ₁ε_pd : (σ₁ε ε).PosDef := by
      simpa [σ₁ε] using cMatrixPSDRegularization_posDef_of_pos hσ₁ hε
    have hσ₂ε_pd : (σ₂ε ε).PosDef := by
      simpa [σ₂ε] using cMatrixPSDRegularization_posDef_of_pos hσ₂ hε
    simpa [ρtε, σtε] using
      sandwichedRenyiQ_jointConcave_lowAlpha_posDef
        (a := a) (ρ₁ := ρ₁ε ε) (ρ₂ := ρ₂ε ε)
        (σ₁ := σ₁ε ε) (σ₂ := σ₂ε ε)
        hρ₁ε_pd hρ₂ε_pd hσ₁ε_pd hσ₂ε_pd
        hα_half hα_lt_one ht0 ht1
  have hlimit := le_of_tendsto_of_tendsto hleft hQt_tend hineq_eventual
  simpa [ρt, σt] using hlimit
