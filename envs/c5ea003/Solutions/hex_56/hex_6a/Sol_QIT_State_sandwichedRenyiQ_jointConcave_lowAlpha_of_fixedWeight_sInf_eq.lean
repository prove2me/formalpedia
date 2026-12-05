-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_jointConcave_lowAlpha_of_fixedWeight_sInf_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:29.499049+00:00
-- url     : https://prove2.me/submissions/601de82a-25e2-45e7-8918-04b79e3ec360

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
import Theorems.hex_28.hex_8d.Thm_QIT_State_frankLiebFixedWeightObjective_concave_posDef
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





/-- In the strict low-`alpha` Frank--Lieb range, the Epstein exponent
`c = (1 - alpha) / alpha` is positive. -/
theorem sandwichedRenyiQ_frankLiebExponent_pos
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    0 < (1 - α) / α := by
  have hα_pos : 0 < α := by linarith
  exact div_pos (sub_pos.mpr hα_lt_one) hα_pos

/-- In the strict low-`alpha` Frank--Lieb range, the Epstein exponent
`c = (1 - alpha) / alpha` is less than one. -/
theorem sandwichedRenyiQ_frankLiebExponent_lt_one
    {α : ℝ} (hα_half : 1 / 2 < α) (_hα_lt_one : α < 1) :
    (1 - α) / α < 1 := by
  have hα_pos : 0 < α := by linarith
  rw [div_lt_one hα_pos]
  linarith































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

















































































/-- Strict low-`alpha` specialization of the fixed-weight Frank--Lieb
objective concavity with `c = (1 - alpha) / alpha`. -/
theorem frankLiebFixedWeightObjective_concave_strictLowAlpha
    [Nonempty a] {H ρ₁ ρ₂ σ₁ σ₂ : CMatrix a}
    (hH : H.PosDef)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {α t : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * frankLiebFixedWeightObjective ρ₁ σ₁ H α ((1 - α) / α) +
        (1 - t) * frankLiebFixedWeightObjective ρ₂ σ₂ H α ((1 - α) / α) ≤
      frankLiebFixedWeightObjective
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂) H α ((1 - α) / α) := by
  exact frankLiebFixedWeightObjective_concave_posDef
    (a := a) (H := H) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (σ₁ := σ₁) (σ₂ := σ₂)
    hH hρ₁ hρ₂ hσ₁ hσ₂
    (by linarith) (le_of_lt hα_lt_one)
    (sandwichedRenyiQ_frankLiebExponent_pos hα_half hα_lt_one)
    (sandwichedRenyiQ_frankLiebExponent_lt_one hα_half hα_lt_one)
    ht0 ht1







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























/-- The fixed-weight value set is bounded below on PSD inputs. -/
theorem sandwichedRenyiQFixedWeightValueSet_bddBelow
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (α : ℝ) :
    BddBelow (sandwichedRenyiQFixedWeightValueSet ρ σ α) :=
  ⟨0, sandwichedRenyiQFixedWeightValueSet_lowerBound_zero hρ hσ α⟩



/-- Any fixed-weight value bounds the infimum of the fixed-weight family from
above. -/
theorem sandwichedRenyiQFixedWeightValueSet_sInf_le_fixedWeight
    {ρ σ H : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hH : H.PosDef) (α : ℝ) :
    sInf (sandwichedRenyiQFixedWeightValueSet ρ σ α) ≤
      frankLiebFixedWeightObjective ρ σ H α ((1 - α) / α) :=
  csInf_le (sandwichedRenyiQFixedWeightValueSet_bddBelow hρ hσ α)
    (sandwichedRenyiQFixedWeightValueSet_mem hH α)























/-- The fixed-weight value family is nonempty, using the identity weight. -/
theorem sandwichedRenyiQFixedWeightValueSet_nonempty
    [Nonempty a] (ρ σ : CMatrix a) (α : ℝ) :
    (sandwichedRenyiQFixedWeightValueSet ρ σ α).Nonempty := by
  refine ⟨frankLiebFixedWeightObjective ρ σ (1 : CMatrix a) α ((1 - α) / α), ?_⟩
  exact sandwichedRenyiQFixedWeightValueSet_mem (ρ := ρ) (σ := σ)
    (H := (1 : CMatrix a)) Matrix.PosDef.one α























































































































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
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {α t : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hQ₁ :
      sInf (sandwichedRenyiQFixedWeightValueSet ρ₁ σ₁ α) =
        sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁.posSemidef α)
    (hQ₂ :
      sInf (sandwichedRenyiQFixedWeightValueSet ρ₂ σ₂ α) =
        sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂.posSemidef α)
    (hQt :
      sInf (sandwichedRenyiQFixedWeightValueSet
          (cMatrixConvexCombination t ρ₁ ρ₂)
          (cMatrixConvexCombination t σ₁ σ₂) α) =
        sandwichedRenyiQ
          (cMatrixConvexCombination t ρ₁ ρ₂)
          (cMatrixConvexCombination t σ₁ σ₂)
          (sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1)
          (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
            ht0 ht1)
          α) :
    t * sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁.posSemidef α +
        (1 - t) * sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂.posSemidef α ≤
      sandwichedRenyiQ
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂)
        (sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1)
        (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
          ht0 ht1)
        α := by
  let ρt : CMatrix a := cMatrixConvexCombination t ρ₁ ρ₂
  let σt : CMatrix a := cMatrixConvexCombination t σ₁ σ₂
  let Q₁ : ℝ := sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁.posSemidef α
  let Q₂ : ℝ := sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂.posSemidef α
  have hρt : ρt.PosSemidef := by
    simpa [ρt] using sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1
  have hσt_psd : σt.PosSemidef := by
    simpa [σt] using
      sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
        ht0 ht1
  have hlower :
      t * Q₁ + (1 - t) * Q₂ ∈
        lowerBounds (sandwichedRenyiQFixedWeightValueSet ρt σt α) := by
    intro y hy
    rcases hy with ⟨H, hH, rfl⟩
    have hQ₁_le :
        Q₁ ≤ frankLiebFixedWeightObjective ρ₁ σ₁ H α ((1 - α) / α) := by
      simpa [Q₁, hQ₁] using
        sandwichedRenyiQFixedWeightValueSet_sInf_le_fixedWeight
          hρ₁ hσ₁.posSemidef hH α
    have hQ₂_le :
        Q₂ ≤ frankLiebFixedWeightObjective ρ₂ σ₂ H α ((1 - α) / α) := by
      simpa [Q₂, hQ₂] using
        sandwichedRenyiQFixedWeightValueSet_sInf_le_fixedWeight
          hρ₂ hσ₂.posSemidef hH α
    have hlinear :
        t * Q₁ + (1 - t) * Q₂ ≤
          t * frankLiebFixedWeightObjective ρ₁ σ₁ H α ((1 - α) / α) +
            (1 - t) * frankLiebFixedWeightObjective ρ₂ σ₂ H α ((1 - α) / α) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hQ₁_le ht0)
        (mul_le_mul_of_nonneg_left hQ₂_le (sub_nonneg.mpr ht1))
    have hconc :
        t * frankLiebFixedWeightObjective ρ₁ σ₁ H α ((1 - α) / α) +
            (1 - t) * frankLiebFixedWeightObjective ρ₂ σ₂ H α ((1 - α) / α) ≤
          frankLiebFixedWeightObjective ρt σt H α ((1 - α) / α) := by
      simpa [ρt, σt] using
        frankLiebFixedWeightObjective_concave_strictLowAlpha
          (a := a) (H := H) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (σ₁ := σ₁) (σ₂ := σ₂)
          hH hρ₁ hρ₂ hσ₁ hσ₂ hα_half hα_lt_one ht0 ht1
    exact hlinear.trans hconc
  have hle_sInf :
      t * Q₁ + (1 - t) * Q₂ ≤
        sInf (sandwichedRenyiQFixedWeightValueSet ρt σt α) :=
    le_csInf (sandwichedRenyiQFixedWeightValueSet_nonempty ρt σt α) hlower
  have hQt' :
      sInf (sandwichedRenyiQFixedWeightValueSet ρt σt α) =
        sandwichedRenyiQ ρt σt hρt hσt_psd α := by
    simpa [ρt, σt, hρt, hσt_psd] using hQt
  calc
    t * sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁.posSemidef α +
        (1 - t) * sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂.posSemidef α =
        t * Q₁ + (1 - t) * Q₂ := rfl
    _ ≤ sInf (sandwichedRenyiQFixedWeightValueSet ρt σt α) := hle_sInf
    _ = sandwichedRenyiQ ρt σt hρt hσt_psd α := hQt'
    _ = sandwichedRenyiQ
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂)
        (sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1)
        (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
          ht0 ht1)
        α := by
          simp [ρt, σt]
