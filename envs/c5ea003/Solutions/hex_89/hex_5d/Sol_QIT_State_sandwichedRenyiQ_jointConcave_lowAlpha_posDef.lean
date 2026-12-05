-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_jointConcave_lowAlpha_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:52:29.215655+00:00
-- url     : https://prove2.me/submissions/af5f7c4d-4b52-4b99-98dd-155e0b29cddd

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
import Theorems.hex_56.hex_6a.Thm_QIT_State_sandwichedRenyiQ_jointConcave_lowAlpha_of_fixedWeight_sInf_eq
import Theorems.hex_71.hex_bb.Thm_QIT_State_sandwichedRenyiQ_le_frankLiebFixedWeightObjective_posDef
import Theorems.hex_6f.hex_03.Thm_QIT_State_sandwichedRenyiQ_mem_fixedWeightValueSet_posDef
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
/-- Positive definite matrices are closed under binary convex combinations. -/
theorem cMatrixConvexCombination_posDef
    {A B : CMatrix a} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cMatrixConvexCombination t A B).PosDef := by
  have hconv : (t • A + (1 - t) • B).PosDef :=
    Matrix.PosDef.convexCombination hA hB ht0 ht1
  simpa [cMatrixConvexCombination_eq_real_smul] using hconv























/-- The inner Epstein matrix `K† σ^c K` is PSD for PSD `σ`. -/
theorem epsteinTraceTerm_inner_posSemidef
    (K : CMatrix a) {σ : CMatrix a} (hσ : σ.PosSemidef) (c : ℝ) :
    (star K * CFC.rpow σ c * K).PosSemidef := by
  have hσc : (CFC.rpow σ c).PosSemidef :=
    cMatrix_rpow_posSemidef (A := σ) (s := c) hσ
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same hσc K



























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







































/-- The fixed Frank--Lieb weight `H^(-1/2)` is Hermitian. -/
theorem frankLieb_weight_isHermitian
    {H : CMatrix a} (hH : H.PosDef) :
    (CFC.rpow H (-(1 / 2 : ℝ))).IsHermitian :=
  (cMatrix_rpow_posSemidef
    (A := H) (s := -(1 / 2 : ℝ)) hH.posSemidef).isHermitian

/-- The fixed-weight Frank--Lieb inner term
`H^(-1/2) σ^c H^(-1/2)` is PSD. -/
theorem frankLieb_sigmaTerm_inner_posSemidef
    {H σ : CMatrix a} (hH : H.PosDef) (hσ : σ.PosSemidef) (c : ℝ) :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    (K * CFC.rpow σ c * K).PosSemidef := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  have hKstar : star K = K := by
    simpa [K] using (frankLieb_weight_isHermitian (a := a) hH).eq
  have hinner : (star K * CFC.rpow σ c * K).PosSemidef :=
    epsteinTraceTerm_inner_posSemidef K hσ c
  rw [hKstar] at hinner
  simpa [K] using hinner

/-- The fixed-weight Frank--Lieb trace term is nonnegative. -/
theorem frankLieb_sigmaTerm_nonneg
    {H σ : CMatrix a} (hH : H.PosDef) (hσ : σ.PosSemidef) (c : ℝ) :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    0 ≤ ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  have hinner : (K * CFC.rpow σ c * K).PosSemidef := by
    simpa [K] using frankLieb_sigmaTerm_inner_posSemidef
      (a := a) (H := H) (σ := σ) hH hσ c
  have hpow : (CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).PosSemidef :=
    cMatrix_rpow_posSemidef
      (A := K * CFC.rpow σ c * K) (s := 1 / c) hinner
  simpa [K] using (Matrix.PosSemidef.trace_nonneg hpow).1

























































































theorem sandwichedRenyiQFixedWeightValueSet_mem
    {ρ σ H : CMatrix a} (hH : H.PosDef) (α : ℝ) :
    frankLiebFixedWeightObjective ρ σ H α ((1 - α) / α) ∈
      sandwichedRenyiQFixedWeightValueSet ρ σ α :=
  ⟨H, hH, rfl⟩





/-- Fixed-weight Frank--Lieb objective values are nonnegative on PSD inputs. -/
theorem frankLiebFixedWeightObjective_nonneg
    {ρ σ H : CMatrix a}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hH : H.PosDef)
    (α c : ℝ) :
    0 ≤ frankLiebFixedWeightObjective ρ σ H α c := by
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  have hx : 0 ≤ ((ρ * H).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hρ hH.posSemidef
  have hy :
      0 ≤ ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re := by
    simpa [K] using frankLieb_sigmaTerm_nonneg
      (a := a) (H := H) (σ := σ) hH hσ c
  exact mul_nonneg (Real.rpow_nonneg hx α) (Real.rpow_nonneg hy (1 - α))



/-- Zero is a lower bound for the fixed-weight value set on PSD inputs. -/
theorem sandwichedRenyiQFixedWeightValueSet_lowerBound_zero
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (α : ℝ) :
    0 ∈ lowerBounds (sandwichedRenyiQFixedWeightValueSet ρ σ α) := by
  intro y hy
  rcases hy with ⟨H, hH, rfl⟩
  exact frankLiebFixedWeightObjective_nonneg hρ hσ hH α ((1 - α) / α)

/-- Gour/Frank--Lieb lower-bound direction: for positive-definite inputs,
`Q_α(ρ, σ)` is a lower bound for every positive-definite fixed-weight
objective.

This is the noncommutative source-shaped Young lower bound after the
`LL*`/`L*L` rewrite, and replaces the earlier diagonal-only lower-bound
sanity check. -/
theorem sandwichedRenyiQFixedWeightValueSet_lowerBound_sandwichedRenyiQ_posDef
    [Nonempty a] {ρ σ : CMatrix a}
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α ∈
      lowerBounds (sandwichedRenyiQFixedWeightValueSet ρ σ α) := by
  intro y hy
  rcases hy with ⟨H, hH, rfl⟩
  exact sandwichedRenyiQ_le_frankLiebFixedWeightObjective_posDef
    hρ hσ hH hα_half hα_lt_one

/-- Infimum lower-bound direction of Gour's fixed-weight variational formula:
the fixed-weight infimum is at least the sandwiched `Q` value. -/
theorem sandwichedRenyiQFixedWeightValueSet_sInf_ge_sandwichedRenyiQ_posDef
    [Nonempty a] {ρ σ : CMatrix a}
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α ≤
      sInf (sandwichedRenyiQFixedWeightValueSet ρ σ α) := by
  have hnonempty : (sandwichedRenyiQFixedWeightValueSet ρ σ α).Nonempty := by
    refine ⟨frankLiebFixedWeightObjective ρ σ (1 : CMatrix a) α ((1 - α) / α), ?_⟩
    exact sandwichedRenyiQFixedWeightValueSet_mem
      (ρ := ρ) (σ := σ) (H := (1 : CMatrix a)) Matrix.PosDef.one α
  exact le_csInf
    hnonempty
    (sandwichedRenyiQFixedWeightValueSet_lowerBound_sandwichedRenyiQ_posDef
      hρ hσ hα_half hα_lt_one)



/-- Infimum upper-bound direction of Gour's fixed-weight variational formula:
the fixed-weight infimum is at most the sandwiched `Q` value. -/
theorem sandwichedRenyiQFixedWeightValueSet_sInf_le_sandwichedRenyiQ_posDef
    [Nonempty a] {ρ σ : CMatrix a}
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sInf (sandwichedRenyiQFixedWeightValueSet ρ σ α) ≤
      sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α := by
  have hbdd : BddBelow (sandwichedRenyiQFixedWeightValueSet ρ σ α) :=
    ⟨0, sandwichedRenyiQFixedWeightValueSet_lowerBound_zero
      hρ.posSemidef hσ.posSemidef α⟩
  exact csInf_le hbdd
    (sandwichedRenyiQ_mem_fixedWeightValueSet_posDef
      hρ hσ hα_half hα_lt_one)

/-- Positive-definite fixed-weight Frank--Lieb variational formula for the
PSD-friendly low-`α` `Q` functional. -/
theorem sandwichedRenyiQFixedWeightValueSet_sInf_eq_sandwichedRenyiQ_posDef
    [Nonempty a] {ρ σ : CMatrix a}
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sInf (sandwichedRenyiQFixedWeightValueSet ρ σ α) =
      sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α :=
  le_antisymm
    (sandwichedRenyiQFixedWeightValueSet_sInf_le_sandwichedRenyiQ_posDef
      hρ hσ hα_half hα_lt_one)
    (sandwichedRenyiQFixedWeightValueSet_sInf_ge_sandwichedRenyiQ_posDef
      hρ hσ hα_half hα_lt_one)

































































































































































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
    [Nonempty a] {ρ₁ ρ₂ σ₁ σ₂ : CMatrix a}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {α t : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * sandwichedRenyiQ ρ₁ σ₁ hρ₁.posSemidef hσ₁.posSemidef α +
        (1 - t) * sandwichedRenyiQ ρ₂ σ₂ hρ₂.posSemidef hσ₂.posSemidef α ≤
      sandwichedRenyiQ
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂)
        (sandwichedRenyiQ_rho_mix_posSemidef hρ₁.posSemidef hρ₂.posSemidef
          ht0 ht1)
        (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
          ht0 ht1)
        α := by
  let ρt : CMatrix a := cMatrixConvexCombination t ρ₁ ρ₂
  let σt : CMatrix a := cMatrixConvexCombination t σ₁ σ₂
  have hρt : ρt.PosDef := by
    simpa [ρt] using cMatrixConvexCombination_posDef hρ₁ hρ₂ ht0 ht1
  have hσt : σt.PosDef := by
    simpa [σt] using cMatrixConvexCombination_posDef hσ₁ hσ₂ ht0 ht1
  have hQ₁ :
      sInf (sandwichedRenyiQFixedWeightValueSet ρ₁ σ₁ α) =
        sandwichedRenyiQ ρ₁ σ₁ hρ₁.posSemidef hσ₁.posSemidef α :=
    sandwichedRenyiQFixedWeightValueSet_sInf_eq_sandwichedRenyiQ_posDef
      hρ₁ hσ₁ hα_half hα_lt_one
  have hQ₂ :
      sInf (sandwichedRenyiQFixedWeightValueSet ρ₂ σ₂ α) =
        sandwichedRenyiQ ρ₂ σ₂ hρ₂.posSemidef hσ₂.posSemidef α :=
    sandwichedRenyiQFixedWeightValueSet_sInf_eq_sandwichedRenyiQ_posDef
      hρ₂ hσ₂ hα_half hα_lt_one
  have hQt :
      sInf (sandwichedRenyiQFixedWeightValueSet ρt σt α) =
        sandwichedRenyiQ ρt σt hρt.posSemidef hσt.posSemidef α :=
    sandwichedRenyiQFixedWeightValueSet_sInf_eq_sandwichedRenyiQ_posDef
      hρt hσt hα_half hα_lt_one
  simpa [ρt, σt] using
    sandwichedRenyiQ_jointConcave_lowAlpha_of_fixedWeight_sInf_eq
      (a := a) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (σ₁ := σ₁) (σ₂ := σ₂)
      hρ₁.posSemidef hρ₂.posSemidef hσ₁ hσ₂
      hα_half hα_lt_one ht0 ht1 hQ₁ hQ₂ hQt
