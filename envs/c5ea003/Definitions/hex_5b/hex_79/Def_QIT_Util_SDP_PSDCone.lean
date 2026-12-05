-- Prove2me | Definitions.hex_5b.hex_79.Def_QIT_Util_SDP_PSDCone
-- name    : QIT_Util_SDP_PSDCone
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:43.161853+00:00
-- url     : https://prove2.me/theorems/5b79319f-2d7a-5c3f-bebe-6bf0bb95ce8b
-- title:
--   Positive-semidefinite cone as a proper cone
-- statement:
--   The cone of PSD `CMatrix n` matrices as a `ProperCone ℝ (CMatrix n)`.
--   Foundation for conic/SDP strong duality.
--
--   A real nonneg scalar preserves PSD. PSD cone as an `ℝ≥0`-submodule. Quadratic form `xᴴAx` is continuous in `A`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/SDP/PSDCone.lean

import Definitions.hex_5f.hex_60.Def_QIT_Util_Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Positive-semidefinite cone as a proper cone

The cone of PSD `CMatrix n` matrices as a `ProperCone ℝ (CMatrix n)`.
Foundation for conic/SDP strong duality.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Continuous Complex

namespace QIT

universe u

variable (n : Type u)

/-- A real nonneg scalar preserves PSD. -/
 theorem posSemidef_real_smul (c : ℝ) (hc : 0 ≤ c) {M : CMatrix n} (hM : M.PosSemidef) :
    (c • M).PosSemidef := by
  rw [Matrix.PosSemidef]
  refine ⟨?_, ?_⟩
  · show conjTranspose (c • M) = c • M
    rw [Matrix.conjTranspose_smul, hM.1]
    simp
  · intro x
    show 0 ≤ x.sum fun i xi => x.sum fun j xj => star xi * (c • M) i j * xj
    have hpull : x.sum (fun i xi => x.sum (fun j xj =>
        star xi * (c • M) i j * xj)) =
        (c:ℂ) * x.sum (fun i xi => x.sum (fun j xj =>
        star xi * M i j * xj)) := by
      simp only [Finsupp.sum, Finsupp.sum, Matrix.smul_apply, Complex.real_smul,
        Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
    rw [hpull]
    have hc' : 0 ≤ (c:ℂ) := by simp [Complex.le_def, hc]
    exact mul_nonneg hc' (hM.2 x)

section FintypeDecidable

variable [Fintype n] [DecidableEq n]

/-- PSD cone as an `ℝ≥0`-submodule. -/
def psdSubmodule : Submodule NNReal (CMatrix n) :=
  { carrier := { A | A.PosSemidef }
    zero_mem' := (le_refl (0 : CMatrix n)).posSemidef
    add_mem' := fun {A B} hA hB => (add_nonneg hA.nonneg hB.nonneg).posSemidef
    smul_mem' := fun c _ hA => by
      rw [NNReal.smul_def]
      exact QIT.posSemidef_real_smul n (c : ℝ) (NNReal.coe_nonneg c) hA }

end FintypeDecidable

 theorem continuous_conjTranspose' : Continuous (fun A : CMatrix n => conjTranspose A) := by
  refine continuous_pi ?_; intro i
  refine continuous_pi ?_; intro j
  exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

 theorem isClosed_setOf_zero_le_complex : IsClosed ({z : ℂ | 0 ≤ z} : Set ℂ) := by
  have h : ({z : ℂ | 0 ≤ z} : Set ℂ) = {z | 0 ≤ z.re} ∩ {z | z.im = 0} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; constructor
    · intro hz; simp [Complex.le_def] at hz ⊢; tauto
    · rintro ⟨hre, him⟩; simp [Complex.le_def]; exact ⟨hre, him.symm⟩
  rw [h]
  exact (isClosed_Ici.preimage continuous_re).inter
    (isClosed_singleton.preimage continuous_im)

 theorem entry_continuous (i j : n) : Continuous (fun A : CMatrix n => A i j) :=
  (continuous_apply j).comp (continuous_apply i)

/-- Quadratic form `xᴴAx` is continuous in `A`. -/
 theorem continuous_quadraticForm (x : n →₀ ℂ) :
    Continuous (fun A : CMatrix n =>
      (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj)) := by
  classical
  simp only [Finsupp.sum, Finsupp.sum]
  exact continuous_finsetSum x.support fun i _ =>
    continuous_finsetSum x.support fun j _ =>
      Continuous.mul (Continuous.mul continuous_const (QIT.entry_continuous n i j)) continuous_const

section FintypeDecidable

variable [Fintype n] [DecidableEq n]

/-- PSD cone as a `ProperCone ℝ (CMatrix n)`. -/
def psdCone : ProperCone ℝ (CMatrix n) :=
  { psdSubmodule n with
    isClosed' := by
      show IsClosed ({A | A.PosSemidef} : Set (CMatrix n))
      have h : ({A | A.PosSemidef} : Set (CMatrix n)) =
          ({A | A.IsHermitian} ∩
            (⋂ x : n →₀ ℂ,
              {A : CMatrix n | 0 ≤ x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj})) := by
        ext A; simp [Matrix.PosSemidef, Set.mem_iInter]
      rw [h]
      refine IsClosed.inter ?herm ?quad
      · have hH : {A : CMatrix n | A.IsHermitian} = {A | conjTranspose A = A} := by
          ext A; simp [Matrix.IsHermitian]
        rw [hH]; exact isClosed_eq (QIT.continuous_conjTranspose' n) continuous_id
      · exact isClosed_iInter fun x =>
          QIT.isClosed_setOf_zero_le_complex.preimage (QIT.continuous_quadraticForm n x) }



end FintypeDecidable

end QIT


