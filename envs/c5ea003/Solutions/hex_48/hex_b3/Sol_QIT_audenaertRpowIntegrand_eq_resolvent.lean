-- Prove2me | solution 1 for QIT.audenaertRpowIntegrand_eq_resolvent
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:42.13148+00:00
-- url     : https://prove2.me/submissions/cdfc3d04-2213-4a15-9512-1474907f1d3b

import Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/


















/-!
# Audenaert fractional-power resolvent API

This module packages the mathlib CFC existential-measure representation for
finite complex matrices and adds the resolvent bridge used in Audenaert's
Appendix A argument.  The measure theorem is intentionally restricted to
`p ∈ (0, 1)`; the endpoint facts for `0` and `1` are exposed separately.

The source proof uses this fractional-power/resolvent reduction before the
block-decomposition positivity argument
[Audenaert2006QuantumChernoff, audenaert-2006-quantum-chernoff.tex:478-550].
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator
open Matrix MeasureTheory Set intervalIntegral

open QIT

universe u v









variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution {p r : ℝ} {A : CMatrix a}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) (hA : A.PosSemidef) :
    audenaertRpowIntegrand p r A = audenaertResolventIntegrand p r A := by
  have hA_nonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hself : IsSelfAdjoint A := hA.isHermitian
  have hq_nonneg : quasispectrum ℝ A ⊆ Set.Ici (0 : ℝ) := by
    intro x hx
    exact NonnegSpectrumClass.quasispectrum_nonneg_of_nonneg A hA_nonneg x hx
  have hx_nonneg : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
    intro x hx
    exact hq_nonneg (spectrum_subset_quasispectrum ℝ A hx)
  have hden : ∀ x ∈ spectrum ℝ A, r + x ≠ 0 := by
    intro x hx hzero
    have hx0 := hx_nonneg x hx
    linarith
  have hfcont : ContinuousOn (Real.rpowIntegrand₀₁ p r) (quasispectrum ℝ A) := by
    exact (Real.continuousOn_rpowIntegrand₀₁_uncurry hp (quasispectrum ℝ A) hq_nonneg).uncurry_left r hr
  have halg : algebraMap ℝ (CMatrix a) r = r • (1 : CMatrix a) := by
    ext i j
    rw [Matrix.algebraMap_matrix_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  dsimp [audenaertRpowIntegrand, audenaertResolventIntegrand]
  calc
    cfcₙ (Real.rpowIntegrand₀₁ p r) A = cfc (Real.rpowIntegrand₀₁ p r) A := by
      rw [cfcₙ_eq_cfc (a := A) (f := Real.rpowIntegrand₀₁ p r) (hf := hfcont)]
    _ = cfc (fun x : ℝ => r ^ (p - 1) * x / (r + x)) A := by
      apply cfc_congr
      intro x hx
      exact Real.rpowIntegrand₀₁_eq_pow_div hp (le_of_lt hr) (hx_nonneg x hx)
    _ = cfc (fun x : ℝ => (r ^ (p - 1) * x) / (r + x)) A := by
      congr with x
    _ = cfc (fun x : ℝ => r ^ (p - 1) * x) A *
        Ring.inverse (cfc (fun x : ℝ => r + x) A) := by
      rw [cfc_map_div (fun x : ℝ => r ^ (p - 1) * x)
        (fun x : ℝ => r + x) A hden (ha := hself)]
    _ = (r ^ (p - 1)) • A * Ring.inverse (algebraMap ℝ (CMatrix a) r + A) := by
      rw [cfc_const_mul_id (R := ℝ) (r := r ^ (p - 1)) (a := A) (ha := hself),
        cfc_const_add (R := ℝ) (r := r) (f := fun x : ℝ => x) (a := A) (ha := hself),
        cfc_id' ℝ A (ha := hself)]
    _ = (r ^ (p - 1)) • A * Ring.inverse (A + r • (1 : CMatrix a)) := by
      congr 2
      rw [halg, add_comm]
    _ = (r ^ (p - 1)) • A * (A + r • (1 : CMatrix a))⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
    _ = r ^ (p - 1) • (A * (A + r • (1 : CMatrix a))⁻¹) := by
      rw [smul_mul_assoc]
