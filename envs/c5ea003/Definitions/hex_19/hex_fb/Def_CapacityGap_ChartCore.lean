-- Prove2me | Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
-- name    : CapacityGap_ChartCore
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:33.840352+00:00
-- url     : https://prove2.me/theorems/19fba6e2-d43e-534e-8028-e3926ca6a4de
-- title:
--   Nonsingularity of a uniformly chosen alternating form in even dimension
-- statement:
--   Nonsingularity of a uniformly chosen alternating form in even dimension.
--
--   Evaluate all radical equations except at one chosen pivot. Singular forms in the independent upper-entry model.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartCore.lean

import Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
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

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/
noncomputable section
namespace Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]





/-- Evaluate all radical equations except at one chosen pivot. -/
 def response {m : ℕ} (x : Fin m → K) (j : Fin m) :
    (UpperPairs (Fin m) → K) →+ ({i : Fin m // i ≠ j} → K) where
  toFun J i := ∑ t, x t * matrix J t i.val
  map_zero' := by
    ext i
    simp [matrix]
  map_add' J H := by
    ext i
    change (∑ t, x t * matrix (J+H) t i.val) = _ + _
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases lt_trichotomy t i.val with h|h|h
    · simp [matrix,h,mul_add]
    · simp [matrix,h]
    · simp [matrix,h,h.not_gt,mul_add, neg_add_rev, mul_neg]
      ring








/-- Singular forms in the independent upper-entry model. -/
def singular (K : Type*) [Field K] [Fintype K] (m : ℕ) : Finset (UpperPairs (Fin m) → K) := by
  classical
  exact univ.filter fun J => LinearMap.ker (matrix J).toBilin' ≠ ⊥



end Nonadditivity.ChartCore


