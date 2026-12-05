-- Prove2me | solution 1 for QIT.State.frankLiebSourceSigmaTerm_eq_frankLieb_sigmaTerm
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:36:13.38573+00:00
-- url     : https://prove2.me/submissions/fc7887de-29f6-4e6e-be47-902f04536179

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
import Theorems.hex_8a.hex_81.Thm_QIT_cMatrix_rpow_nonsing_inv_eq_rpow_neg
import Theorems.hex_13.hex_71.Thm_QIT_cMatrix_rpow_posDef_of_posDef
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix








































































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State















/-- PSD power traces unfold to the sum of eigenvalue powers. -/
theorem psdTracePower_eq_sum_eigenvalues_rpow
    (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    psdTracePower A hA p = ∑ i, hA.isHermitian.eigenvalues i ^ p := by
  rw [psdTracePower]
  change (Matrix.trace (A ^ p)).re = ∑ i, hA.isHermitian.eigenvalues i ^ p
  rw [CFC.rpow_eq_cfc_real (a := A) (y := p)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_apply]





section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder











































































































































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







/-- The inner matrix in Gour's source-shaped sigma term is positive
definite for positive-definite `σ` and `H`. -/
theorem frankLiebSourceSigmaTerm_inner_posDef
    {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef) (c : ℝ) :
    let D : CMatrix a := CFC.rpow σ (-(c / 2))
    (D * H * D).PosDef := by
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  have hD : D.PosDef := by
    simpa [D] using cMatrix_rpow_posDef_of_posDef hσ (-(c / 2))
  have hDstar : star D = D := hD.isHermitian.eq
  have hconj : (D * H * star D).PosDef := by
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hD.isUnit]
    exact hH
  rwa [hDstar] at hconj











/-- Positive-definite matrices with the same characteristic polynomial have
the same real trace of every real power.

This packages the finite-dimensional spectral bookkeeping needed for Gour's
`LL*`/`L*L` step. -/
theorem psdTracePower_eq_of_posDef_charpoly_eq
    {A B : CMatrix a} (hA : A.PosDef) (hB : B.PosDef) (p : ℝ)
    (hchar : A.charpoly = B.charpoly) :
    psdTracePower A hA.posSemidef p =
      psdTracePower B hB.posSemidef p := by
  have heigs :
      hA.posSemidef.isHermitian.eigenvalues =
        hB.posSemidef.isHermitian.eigenvalues := by
    exact
      ((hA.posSemidef.isHermitian).eigenvalues_eq_eigenvalues_iff
        hB.posSemidef.isHermitian).mpr hchar
  rw [psdTracePower_eq_sum_eigenvalues_rpow,
    psdTracePower_eq_sum_eigenvalues_rpow]
  rw [heigs]























































































































































































































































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
    {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef) {c : ℝ} :
    let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
    frankLiebSourceSigmaTerm σ H c =
      ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re := by
  let s : ℝ := c / 2
  let D : CMatrix a := CFC.rpow σ (-s)
  let S : CMatrix a := CFC.rpow σ s
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  let L : CMatrix a := D * H * D
  let R : CMatrix a := K * CFC.rpow σ c * K
  let X : CMatrix a := S * K
  have hL : L.PosDef := by
    simpa [L, D, s] using frankLiebSourceSigmaTerm_inner_posDef
      (a := a) (σ := σ) (H := H) hσ hH c
  have hR : R.PosDef := by
    simpa [R, K] using frankLieb_sigmaTerm_inner_posDef
      (a := a) (H := H) (σ := σ) hH hσ c
  have hSstar : star S = S := by
    exact (cMatrix_rpow_posDef_of_posDef hσ s).isHermitian.eq
  have hKstar : star K = K := by
    exact (cMatrix_rpow_posDef_of_posDef hH (-(1 / 2 : ℝ))).isHermitian.eq
  have hDS : D * S = 1 := by
    simpa [D, S, s] using
      (CFC.rpow_neg_mul_rpow (a := σ) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hSD : S * D = 1 := by
    simpa [D, S, s] using
      (CFC.rpow_mul_rpow_neg (a := σ) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hK2 : K * K = H⁻¹ := by
    have hpow : K * K = CFC.rpow H (-1 : ℝ) := by
      calc
        K * K = CFC.rpow H (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by
          simpa [K] using
            (CFC.rpow_add (a := H) (x := -(1 / 2 : ℝ))
              (y := -(1 / 2 : ℝ)) hH.isUnit).symm
        _ = CFC.rpow H (-1 : ℝ) := by ring_nf
    have hinv : CFC.rpow H (-1 : ℝ) = H⁻¹ := by
      calc
        CFC.rpow H (-1 : ℝ) = CFC.rpow H⁻¹ (1 : ℝ) :=
          (cMatrix_rpow_nonsing_inv_eq_rpow_neg
            (a := a) (B := H) hH (1 : ℝ)).symm
        _ = H⁻¹ := by
          exact CFC.rpow_one H⁻¹
            (ha := Matrix.nonneg_iff_posSemidef.mpr hH.inv.posSemidef)
    rw [hpow, hinv]
  have hS2 : S * S = CFC.rpow σ c := by
    calc
      S * S = CFC.rpow σ (s + s) := by
        simpa [S] using
          (CFC.rpow_add (a := σ) (x := s) (y := s) hσ.isUnit).symm
      _ = CFC.rpow σ c := by
        congr 1
        simp [s]
  let V : CMatrix a := S * H⁻¹ * S
  have hLV : L * V = 1 := by
    calc
      L * V = (D * H * D) * (S * H⁻¹ * S) := rfl
      _ = (D * H) * ((D * S) * (H⁻¹ * S)) := by
        simp [Matrix.mul_assoc]
      _ = (D * H) * (H⁻¹ * S) := by
        rw [hDS, Matrix.one_mul]
      _ = D * (H * H⁻¹) * S := by
        simp [Matrix.mul_assoc]
      _ = D * (1 : CMatrix a) * S := by
        rw [Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)]
      _ = 1 := by
        simpa [Matrix.mul_assoc] using hDS
  have hLinv : L⁻¹ = V := by
    have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL.isUnit
    calc
      L⁻¹ = L⁻¹ * 1 := by simp
      _ = L⁻¹ * (L * V) := by rw [hLV]
      _ = (L⁻¹ * L) * V := by simp [Matrix.mul_assoc]
      _ = V := by
        rw [Matrix.nonsing_inv_mul L hdet, Matrix.one_mul]
  have hXstar : star X = K * S := by
    simp [X, hSstar, hKstar]
  have hX_left : X * star X = L⁻¹ := by
    calc
      X * star X = (S * K) * (K * S) := by
        rw [hXstar]
      _ = S * (K * K) * S := by
        simp [Matrix.mul_assoc]
      _ = S * H⁻¹ * S := by
        rw [hK2]
      _ = L⁻¹ := hLinv.symm
  have hX_right : star X * X = R := by
    calc
      star X * X = (K * S) * (S * K) := by
        rw [hXstar]
      _ = K * (S * S) * K := by
        simp [Matrix.mul_assoc]
      _ = K * CFC.rpow σ c * K := by
        rw [hS2]
      _ = R := rfl
  have hchar : (L⁻¹).charpoly = R.charpoly := by
    calc
      (L⁻¹).charpoly = (X * star X).charpoly := by rw [hX_left]
      _ = (star X * X).charpoly := Matrix.charpoly_mul_comm X (star X)
      _ = R.charpoly := by rw [hX_right]
  have htrace :
      psdTracePower L⁻¹ hL.inv.posSemidef (1 / c) =
        psdTracePower R hR.posSemidef (1 / c) :=
    psdTracePower_eq_of_posDef_charpoly_eq hL.inv hR (1 / c) hchar
  calc
    frankLiebSourceSigmaTerm σ H c =
        psdTracePower L⁻¹ hL.inv.posSemidef (1 / c) := by
          change ((CFC.rpow L (-(1 / c))).trace).re =
            ((CFC.rpow L⁻¹ (1 / c)).trace).re
          rw [← cMatrix_rpow_nonsing_inv_eq_rpow_neg
            (a := a) (B := L) hL (1 / c)]
    _ = psdTracePower R hR.posSemidef (1 / c) := htrace
    _ = ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re := by
          rfl
