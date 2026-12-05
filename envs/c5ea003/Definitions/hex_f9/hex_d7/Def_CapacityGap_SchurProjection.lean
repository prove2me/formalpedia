-- Prove2me | Definitions.hex_f9.hex_d7.Def_CapacityGap_SchurProjection
-- name    : CapacityGap_SchurProjection
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:56:16.218715+00:00
-- url     : https://prove2.me/theorems/f9d72481-88ae-54c5-a7a1-05a8479e3048
-- title:
--   The geometric residual pairing in core tensor coordinates is the tested Schur complement
-- statement:
--   The geometric residual pairing in core tensor coordinates is the tested Schur complement.
--
--   The core span agrees with the mask span used by the completion theorem. Coefficients of the correction in the selected core. Coordinate completion makes the matrix minor used in the explicit Schur inverse invertible.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SchurProjection.lean

import Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! The geometric residual pairing in core tensor coordinates is the tested Schur complement. -/
noncomputable section
namespace Nonadditivity.SchurProjection
open Finset ChartCore RandomForm
open scoped Matrix Classical
variable {K I S Q A : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

def coreSpan (core : S ↪ I) : Submodule K (I → K) :=
  Submodule.span K (Set.range (fun s : S => Pi.single (core s) (1:K)))

omit [DecidableEq S] in
/-- The core span agrees with the mask span used by the completion theorem. -/
theorem coreSpan_eq (core : S ↪ I) : coreSpan (K:=K) core =
    CoreCompletion.maskSpan (Pi.basisFun K I) (univ.image core) := by
  classical
  unfold coreSpan CoreCompletion.maskSpan
  congr 1
  ext x
  simp [Pi.basisFun_apply,Set.mem_range,Set.mem_image]
/-- Coefficients of the correction in the selected core. -/
def coefficients (J : UpperPairs I → K) (core : S ↪ I) : Matrix S I K :=
  ((matrix J).submatrix core core)⁻¹ * (matrix J).submatrix core id

def projected (J : UpperPairs I → K) (core : S ↪ I) (i : I) : I → K :=
  Pi.single i 1 - ∑ s, coefficients J core s i • Pi.single (core s) 1

/-- Coordinate completion makes the matrix minor used in the explicit Schur inverse invertible. -/
theorem minor_isUnit (J : UpperPairs I → K) (core : S ↪ I) (h₂ : (2:K)≠0)
    (hr : CoreCompletion.radical (matrix J).toBilin' (coreSpan core)=⊥) :
    IsUnit ((matrix J).submatrix core core).det := by
  classical
  apply isUnit_iff_ne_zero.mpr
  apply Matrix.nondegenerate_iff_det_ne_zero.mp
  apply Matrix.nondegenerate_toBilin'_iff.mp
  have hleft : (((matrix J).submatrix core core).toBilin').SeparatingLeft := by
    intro x hx
    let v : I → K := ∑ s, x s • Pi.single (core s) 1
    have hv : v ∈ coreSpan core :=
      Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩))
    have hz (s : S) : (matrix J).toBilin' v (Pi.single (core s) 1)=0 := by
      have h := hx (Pi.single s 1)
      have hh : (∑ c, x c * matrix J (core c) (core s)) = 0 := by
        simpa [Matrix.toBilin'_apply,Pi.single_apply,mul_ite] using h
      simp only [v,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Matrix.toBilin'_single,smul_eq_mul]
      exact hh
    have spanKer : coreSpan core ≤ LinearMap.ker ((matrix J).toBilin' v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact hz s
    have hrad : v ∈ CoreCompletion.radical (matrix J).toBilin' (coreSpan core) :=
      ⟨hv,fun y hy => LinearMap.mem_ker.mp (spanKer hy)⟩
    have hvz : v=0 := by rwa [hr] at hrad
    funext s
    have hh := congrFun hvz (core s)
    simpa [v,Finset.sum_apply,Pi.single_apply,mul_ite,core.injective.eq_iff] using hh
  exact (ChartCore.submatrix_isAlt J core h₂).isRefl.nondegenerate_iff_separatingLeft.mpr hleft

 theorem entry (J : UpperPairs I → K) (core : S ↪ I) (i j : I) :
    (matrix J).toBilin' (Pi.single i 1) (projected J core j) =
    matrix J i j - ∑ s, matrix J i (core s) * coefficients J core s j := by
  simp [projected,map_sum,mul_comm]

theorem core_zero (J : UpperPairs I → K) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (s : S) (i : I) :
    (matrix J).toBilin' (Pi.single (core s) 1) (projected J core i)=0 := by
  rw [Nonadditivity.SchurProjection.entry,sub_eq_zero]
  have h := Matrix.mul_nonsing_inv_cancel_left ((matrix J).submatrix core core) ((matrix J).submatrix core id) hi
  exact (congrFun (congrFun h s) i).symm

theorem projected_mem (J : UpperPairs I → K) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (i : I) :
    projected J core i ∈ (matrix J).toBilin'.orthogonal (coreSpan core) := by
  have hs : coreSpan core ≤ LinearMap.ker ((matrix J).toBilin'.flip (projected J core i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact core_zero J core hi s i
  exact fun _ hy => LinearMap.mem_ker.mp (hs hy)





end Nonadditivity.SchurProjection


