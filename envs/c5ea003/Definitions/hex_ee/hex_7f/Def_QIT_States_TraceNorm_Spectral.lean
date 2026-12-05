-- Prove2me | Definitions.hex_ee.hex_7f.Def_QIT_States_TraceNorm_Spectral
-- name    : QIT_States_TraceNorm_Spectral
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:37.373326+00:00
-- url     : https://prove2.me/theorems/ee7ffff0-3977-5273-b970-fd348ba7a86e
-- title:
--   Spectral trace-norm bridge
-- statement:
--   This module proves the finite-dimensional bridge from the local trace-norm
--   definition `Tr sqrt(Mᴴ * M)` to the singular-value sum used by the trace-norm
--   variational route. The source claim is registered as
--   `m5-trace-norm-definition-and-singular-values`.
--
--   Canonical non-unital C⋆-algebra structure on finite complex matrices, needed locally for the operator-norm bound below; carried by the L2-operator norm scope opened above. A positive semidefinite finite matrix is bounded above by its trace times the identity. The operator norm of a PSD matrix is controlled by its trace.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/TraceNorm/Spectral.lean

import Definitions.hex_e9.hex_07.Def_QIT_States_TraceNorm_Distance
import Definitions.hex_18.hex_75.Def_QIT_Util_SDP_HermitianPSDTraceDuality
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Spectral trace-norm bridge

This module proves the finite-dimensional bridge from the local trace-norm
definition `Tr sqrt(Mᴴ * M)` to the singular-value sum used by the trace-norm
variational route. The source claim is registered as
`m5-trace-norm-definition-and-singular-values`.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]





































namespace State

/-- Canonical non-unital C⋆-algebra structure on finite complex matrices,
needed locally for the operator-norm bound below; carried by the L2-operator
norm scope opened above. -/
noncomputable local instance : NonUnitalCStarAlgebra (CMatrix a) := ⟨⟩

/-- A positive semidefinite finite matrix is bounded above by its trace times the
identity. -/
theorem posSemidef_le_trace_re_smul_one {A : CMatrix a} (hA : A.PosSemidef) :
    A ≤ (((A.trace.re : ℝ) : ℂ) • (1 : CMatrix a)) := by
  classical
  rw [Matrix.le_iff]
  let U : Matrix.unitaryGroup a ℂ := hA.1.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)
  have hdiag : A = (U : CMatrix a) * D * star (U : CMatrix a) := by
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hA.1.spectral_theorem
  have heig_sum : ∑ i, hA.1.eigenvalues i = A.trace.re := by
    have hc : A.trace = ∑ i, ((hA.1.eigenvalues i : ℝ) : ℂ) := by
      exact hA.1.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re hc
    simpa using hre.symm
  have heig_le_trace : ∀ i, hA.1.eigenvalues i ≤ A.trace.re := by
    intro i
    have hnonneg (j : a) : 0 ≤ hA.1.eigenvalues j := hA.eigenvalues_nonneg j
    calc hA.1.eigenvalues i
        ≤ hA.1.eigenvalues i +
            ∑ j ∈ Finset.univ.erase i, hA.1.eigenvalues j :=
          le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hnonneg j))
      _ = ∑ j, hA.1.eigenvalues j := by
          rw [add_comm]
          exact Finset.sum_erase_add (s := Finset.univ)
            (f := fun j => hA.1.eigenvalues j) (Finset.mem_univ i)
      _ = A.trace.re := heig_sum
  let c : ℂ := ((A.trace.re : ℝ) : ℂ)
  have hsub :
      c • (1 : CMatrix a) - A =
        (U : CMatrix a) * (c • (1 : CMatrix a) - D) * star (U : CMatrix a) := by
    have hunit_scalar :
        (U : CMatrix a) * (c • (1 : CMatrix a)) * star (U : CMatrix a) =
          c • (1 : CMatrix a) := by
      have hunit : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
        simp
      calc
        (U : CMatrix a) * (c • (1 : CMatrix a)) * star (U : CMatrix a) =
            c • ((U : CMatrix a) * (1 : CMatrix a) * star (U : CMatrix a)) := by
          simp
        _ = c • (1 : CMatrix a) := by
          simp [hunit]
    calc
      c • (1 : CMatrix a) - A =
          c • (1 : CMatrix a) - (U : CMatrix a) * D * star (U : CMatrix a) := by
        rw [hdiag]
      _ = (U : CMatrix a) * (c • (1 : CMatrix a)) * star (U : CMatrix a) -
            (U : CMatrix a) * D * star (U : CMatrix a) := by
        rw [hunit_scalar]
      _ = (U : CMatrix a) * (c • (1 : CMatrix a) - D) * star (U : CMatrix a) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
  have hdiag_sub :
      c • (1 : CMatrix a) - D =
        Matrix.diagonal fun i => (((A.trace.re - hA.1.eigenvalues i : ℝ) : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, c]
    · simp [D, Matrix.diagonal, hij]
  rw [hsub]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (U : CMatrix a))]
  rw [hdiag_sub]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast sub_nonneg.mpr (heig_le_trace i)

set_option maxHeartbeats 900000 in
/-- The operator norm of a PSD matrix is controlled by its trace. -/
theorem norm_le_trace_re_mul_norm_one_of_posSemidef {A : CMatrix a} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re * ‖(1 : CMatrix a)‖ := by
  have hA0 : (0 : CMatrix a) ≤ A := by
    simpa [Matrix.le_iff] using hA
  have hle := posSemidef_le_trace_re_smul_one (a := a) hA
  have hnorm :
      ‖A‖ ≤ ‖(((A.trace.re : ℝ) : ℂ) • (1 : CMatrix a))‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (A := CMatrix a) (a := A)
      (b := (((A.trace.re : ℝ) : ℂ) • (1 : CMatrix a))) hA0 hle
  calc
    ‖A‖ ≤ ‖(((A.trace.re : ℝ) : ℂ) • (1 : CMatrix a))‖ := hnorm
    _ = A.trace.re * ‖(1 : CMatrix a)‖ := by
      rw [norm_smul]
      have htr_nonneg : 0 ≤ A.trace.re := (Matrix.PosSemidef.trace_nonneg hA).1
      rw [Complex.norm_of_nonneg htr_nonneg]

end State

section MeasureTheoryIntegrals

open MeasureTheory

universe w





end MeasureTheoryIntegrals

end

end QIT


