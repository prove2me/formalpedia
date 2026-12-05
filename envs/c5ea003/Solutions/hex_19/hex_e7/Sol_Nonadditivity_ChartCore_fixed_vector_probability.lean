-- Prove2me | solution 1 for Nonadditivity.ChartCore.fixed_vector_probability
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:55.679824+00:00
-- url     : https://prove2.me/submissions/608d18c1-1866-425a-89bb-8ab79478bf76

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Theorems.hex_c4.hex_cf.Thm_Nonadditivity_ListRecovery_fraction_preimage

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/
noncomputable section
namespace Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]







private theorem response_onto {m : ℕ} (x : Fin m → K) {j : Fin m} (hj : x j ≠ 0) :
    Function.Surjective (Nonadditivity.ChartCore.response x j) := by
  intro y
  let J (e : UpperPairs (Fin m)) : K :=
    if ha : e.val.1 = j then y ⟨e.val.2, fun hz => (ne_of_lt e.property) (ha.trans hz.symm)⟩ / x j
    else if e.val.2 = j then -(y ⟨e.val.1,ha⟩ / x j) else 0
  refine ⟨J, funext fun i => ?_⟩
  change ∑ t, x t * matrix J t i.val = y i
  rw [sum_eq_single j]
  · have he : matrix J j i.val = y i / x j := by
      rcases lt_or_gt_of_ne i.property with h|h <;> simp [matrix, J, h, h.not_gt, i.property]
    rw [he]
    field_simp
  · intro t _ ht
    have he : matrix J t i.val = 0 := by
      rcases lt_trichotomy t i.val with h|h|h <;> simp_all [matrix,J,i.property]
    rw [he,mul_zero]
  · simp

private theorem kernel_test {m : ℕ} (J : UpperPairs (Fin m) → K) {x : Fin m → K}
    (hx : x ∈ LinearMap.ker (matrix J).toBilin') (j : Fin m) : Nonadditivity.ChartCore.response x j J = 0 := by
  ext i
  have hh := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single i.val 1)
  simpa [Nonadditivity.ChartCore.response, Matrix.toBilin'_apply, Pi.single_apply, mul_ite] using hh








end Nonadditivity.ChartCore

end

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/

open Nonadditivity
open Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem solution [Fintype K] [DecidableEq K] {m : ℕ}
    (x : Fin m → K) (hx : x ≠ 0) :
    ((univ.filter (fun J : UpperPairs (Fin m) → K =>
      x ∈ LinearMap.ker (matrix J).toBilin')).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → K) ≤ 1 / (Fintype.card K : ℝ)^(m-1) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hx
  let Z := ({0} : Finset ({i : Fin m // i ≠ j} → K))
  have h := ListRecovery.fraction_preimage (Nonadditivity.ChartCore.response x j) (response_onto x hj) Z
  have hsub : univ.filter (fun J : UpperPairs (Fin m) → K => x ∈ LinearMap.ker (matrix J).toBilin') ⊆
      univ.filter (fun J => Nonadditivity.ChartCore.response x j J ∈ Z) := by
    intro J hJ
    simpa [Z] using kernel_test J (mem_filter.mp hJ).2 j
  have hc : Fintype.card {i : Fin m // i ≠ j} = m-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  calc
    _ ≤ ((univ.filter (fun J => Nonadditivity.ChartCore.response x j J ∈ Z)).card:ℝ) /
        Fintype.card (UpperPairs (Fin m) → K) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
    _ = _ := by simpa [Z, hc] using h
