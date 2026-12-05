-- Prove2me | solution 1 for QIT.liebAndo_tensorConcavity_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:39.784998+00:00
-- url     : https://prove2.me/submissions/4e3bcf13-2fa9-42a2-b8bb-03d2ba4f688d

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
import Theorems.hex_2d.hex_1f.Thm_QIT_cMatrix_rpow_tendsto_of_tendsto_posSemidef
import Theorems.hex_a4.hex_50.Thm_QIT_isClosed_cMatrix_posSemidef
import Theorems.hex_4d.hex_65.Thm_QIT_liebAndo_tensorConcavity_posDef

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





















section RpowContinuity

open scoped Matrix.Norms.L2Operator























omit [Fintype a] in
/-- The right-regularization path `A + ε I` tends to `A` as `ε → 0+`. -/
theorem cMatrix_tendsto_add_pos_smul_one
    {A : CMatrix a} :
    Filter.Tendsto (fun ε : ℝ => A + ε • (1 : CMatrix a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds A) := by
  have hcont : Continuous fun ε : ℝ => A + ε • (1 : CMatrix a) := by
    fun_prop
  simpa using (hcont.continuousWithinAt (x := (0 : ℝ))
    (s := Set.Ioi (0 : ℝ))).tendsto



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
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

namespace QIT

noncomputable section

open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]





























/-- Positive semidefiniteness is preserved under limits of eventually PSD
matrix-valued filters. -/
public theorem cMatrix_posSemidef_of_tendsto {ι : Type v}
    [Fintype ι] [DecidableEq ι] {X : Type*} {l : Filter X} [l.NeBot]
    {F : X → CMatrix ι} {A : CMatrix ι}
    (hF : Filter.Tendsto F l (nhds A))
    (hpsd : ∀ᶠ x in l, (F x).PosSemidef) :
    A.PosSemidef :=
  (isClosed_cMatrix_posSemidef (ι := ι)).mem_of_tendsto hF hpsd

/-- Loewner inequalities are preserved under simultaneous limits. -/
public theorem cMatrix_le_of_tendsto {ι : Type v}
    [Fintype ι] [DecidableEq ι] {X : Type*} {l : Filter X} [l.NeBot]
    {F G : X → CMatrix ι} {A B : CMatrix ι}
    (hF : Filter.Tendsto F l (nhds A))
    (hG : Filter.Tendsto G l (nhds B))
    (hle : ∀ᶠ x in l, F x ≤ G x) :
    A ≤ B := by
  have hdiff :
      Filter.Tendsto (fun x : X => G x - F x) l (nhds (B - A)) :=
    hG.sub hF
  have hpsd : (B - A).PosSemidef :=
    cMatrix_posSemidef_of_tendsto hdiff
      (hle.mono fun _ hx => Matrix.le_iff.mp hx)
  exact Matrix.le_iff.mpr hpsd



























omit [Fintype a] [DecidableEq a] in
/-- Tensoring on the right by a convergent matrix family is continuous. -/
public theorem cMatrix_kronecker_tendsto_right
    {b : Type v} [Fintype b] [DecidableEq b]
    {X : Type*} {l : Filter X} {F : X → CMatrix b} {B : CMatrix b}
    (K : CMatrix a) (hF : Filter.Tendsto F l (nhds B)) :
    Filter.Tendsto (fun x : X => Matrix.kronecker K (F x)) l
      (nhds (Matrix.kronecker K B)) := by
  have hcont : Continuous fun M : CMatrix b => Matrix.kronecker K M := by
    apply continuous_matrix
    intro i j
    rcases i with ⟨ia, ib⟩
    rcases j with ⟨ja, jb⟩
    simpa [Matrix.kronecker, Matrix.kroneckerMap_apply] using
      (continuous_const.mul (continuous_apply_apply ib jb) :
        Continuous fun M : CMatrix b => K ia ja * M ib jb)
  exact (hcont.tendsto B).comp hF

/-- Tensor-power continuity in the right tensor factor along PSD-constrained
filters. -/
public theorem cMatrix_tensor_rpow_tendsto_right_of_tendsto_posSemidef
    {b : Type v} [Fintype b] [DecidableEq b]
    {X : Type*} {l : Filter X} {F : X → CMatrix b} {B : CMatrix b}
    (A : CMatrix a) (p : ℝ)
    (hF : Filter.Tendsto F l (nhds B))
    (hFpsd : ∀ᶠ x in l, (F x).PosSemidef)
    (hB : B.PosSemidef) {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun x : X =>
        Matrix.kronecker (CFC.rpow A p) (CFC.rpow (F x) q))
      l
      (nhds (Matrix.kronecker (CFC.rpow A p) (CFC.rpow B q))) := by
  have hpow :
      Filter.Tendsto (fun x : X => CFC.rpow (F x) q) l
        (nhds (CFC.rpow B q)) :=
    cMatrix_rpow_tendsto_of_tendsto_posSemidef hq hF hFpsd hB
  exact
    cMatrix_kronecker_tendsto_right
      (a := a) (b := b) (K := CFC.rpow A p) hpow







end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

open QIT



open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]

public theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    {p : ℝ≥0} (hp : p ∈ Set.Ioo (0 : ℝ≥0) 1)
    {A₁ A₂ : CMatrix a} {B₁ B₂ : CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • Matrix.kronecker
          (CFC.rpow A₁ (p : ℝ)) (CFC.rpow B₁ (1 - (p : ℝ))) +
        (1 - t) •
          Matrix.kronecker
            (CFC.rpow A₂ (p : ℝ)) (CFC.rpow B₂ (1 - (p : ℝ)))
      ≤
    Matrix.kronecker
      (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
      (CFC.rpow (t • B₁ + (1 - t) • B₂) (1 - (p : ℝ))) := by
  let q : ℝ := 1 - (p : ℝ)
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let B₁ε : ℝ → CMatrix b := fun ε => B₁ + ε • (1 : CMatrix b)
  let B₂ε : ℝ → CMatrix b := fun ε => B₂ + ε • (1 : CMatrix b)
  let Bbar : CMatrix b := t • B₁ + (1 - t) • B₂
  let Bbarε : ℝ → CMatrix b := fun ε => t • B₁ε ε + (1 - t) • B₂ε ε
  have hq_pos : 0 < q := by
    have hp_lt_one : (p : ℝ) < 1 := by exact_mod_cast hp.2
    dsimp [q]
    linarith
  have hBbar : Bbar.PosSemidef := by
    exact Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hB₁ ht0)
      (Matrix.PosSemidef.smul hB₂ (sub_nonneg.mpr ht1))
  have hB₁ε_tend : Filter.Tendsto B₁ε l (nhds B₁) := by
    simpa [B₁ε, l] using cMatrix_tendsto_add_pos_smul_one (A := B₁)
  have hB₂ε_tend : Filter.Tendsto B₂ε l (nhds B₂) := by
    simpa [B₂ε, l] using cMatrix_tendsto_add_pos_smul_one (A := B₂)
  have hBbarε_tend : Filter.Tendsto Bbarε l (nhds Bbar) := by
    have htend :
        Filter.Tendsto
          (fun ε : ℝ => t • B₁ε ε + (1 - t) • B₂ε ε)
          l (nhds (t • B₁ + (1 - t) • B₂)) :=
      (hB₁ε_tend.const_smul t).add (hB₂ε_tend.const_smul (1 - t))
    simpa [Bbarε, Bbar] using htend
  have hB₁ε_psd : ∀ᶠ ε in l, (B₁ε ε).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact cMatrix_posSemidef_add_nonneg_smul_one_posSemidef hB₁ hε.le
  have hB₂ε_psd : ∀ᶠ ε in l, (B₂ε ε).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact cMatrix_posSemidef_add_nonneg_smul_one_posSemidef hB₂ hε.le
  have hBbarε_psd : ∀ᶠ ε in l, (Bbarε ε).PosSemidef := by
    filter_upwards [hB₁ε_psd, hB₂ε_psd] with ε h₁ h₂
    exact Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul h₁ ht0)
      (Matrix.PosSemidef.smul h₂ (sub_nonneg.mpr ht1))
  have hleft₁ :
      Filter.Tendsto
        (fun ε : ℝ =>
          Matrix.kronecker
            (CFC.rpow A₁ (p : ℝ)) (CFC.rpow (B₁ε ε) q))
        l
        (nhds (Matrix.kronecker
          (CFC.rpow A₁ (p : ℝ)) (CFC.rpow B₁ q))) :=
    cMatrix_tensor_rpow_tendsto_right_of_tendsto_posSemidef
      (a := a) (b := b) (A := A₁) (p := (p : ℝ))
      hB₁ε_tend hB₁ε_psd hB₁ hq_pos
  have hleft₂ :
      Filter.Tendsto
        (fun ε : ℝ =>
          Matrix.kronecker
            (CFC.rpow A₂ (p : ℝ)) (CFC.rpow (B₂ε ε) q))
        l
        (nhds (Matrix.kronecker
          (CFC.rpow A₂ (p : ℝ)) (CFC.rpow B₂ q))) :=
    cMatrix_tensor_rpow_tendsto_right_of_tendsto_posSemidef
      (a := a) (b := b) (A := A₂) (p := (p : ℝ))
      hB₂ε_tend hB₂ε_psd hB₂ hq_pos
  have hright :
      Filter.Tendsto
        (fun ε : ℝ =>
          Matrix.kronecker
            (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
            (CFC.rpow (Bbarε ε) q))
        l
        (nhds (Matrix.kronecker
          (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
          (CFC.rpow Bbar q))) :=
    cMatrix_tensor_rpow_tendsto_right_of_tendsto_posSemidef
      (a := a) (b := b) (A := t • A₁ + (1 - t) • A₂) (p := (p : ℝ))
      hBbarε_tend hBbarε_psd hBbar hq_pos
  have hleft :
      Filter.Tendsto
        (fun ε : ℝ =>
          t • Matrix.kronecker
            (CFC.rpow A₁ (p : ℝ)) (CFC.rpow (B₁ε ε) q) +
          (1 - t) • Matrix.kronecker
            (CFC.rpow A₂ (p : ℝ)) (CFC.rpow (B₂ε ε) q))
        l
        (nhds
          (t • Matrix.kronecker
            (CFC.rpow A₁ (p : ℝ)) (CFC.rpow B₁ q) +
          (1 - t) • Matrix.kronecker
            (CFC.rpow A₂ (p : ℝ)) (CFC.rpow B₂ q))) :=
    (hleft₁.const_smul t).add (hleft₂.const_smul (1 - t))
  have hineq_eventual :
      (fun ε : ℝ =>
        t • Matrix.kronecker
          (CFC.rpow A₁ (p : ℝ)) (CFC.rpow (B₁ε ε) q) +
        (1 - t) • Matrix.kronecker
          (CFC.rpow A₂ (p : ℝ)) (CFC.rpow (B₂ε ε) q))
        ≤ᶠ[l]
      (fun ε : ℝ =>
        Matrix.kronecker
          (CFC.rpow (t • A₁ + (1 - t) • A₂) (p : ℝ))
          (CFC.rpow (Bbarε ε) q)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have hB₁ε_pos : (B₁ε ε).PosDef := by
      simpa [B₁ε] using
        State.cMatrix_posSemidef_add_pos_smul_one_posDef hB₁ hε
    have hB₂ε_pos : (B₂ε ε).PosDef := by
      simpa [B₂ε] using
        State.cMatrix_posSemidef_add_pos_smul_one_posDef hB₂ hε
    have hpos :=
      liebAndo_tensorConcavity_posDef
        (a := a) (b := b) (p := p) hp
        (A₁ := A₁) (A₂ := A₂)
        (B₁ := B₁ε ε) (B₂ := B₂ε ε)
        hA₁ hA₂ hB₁ε_pos hB₂ε_pos ht0 ht1
    simpa [Bbarε, q] using hpos
  have hlimit :=
    cMatrix_le_of_tendsto hleft hright hineq_eventual
  simpa [q, Bbar] using hlimit
