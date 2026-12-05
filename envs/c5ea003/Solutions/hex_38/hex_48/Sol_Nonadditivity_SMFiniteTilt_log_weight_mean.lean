-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.log_weight_mean
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:17.25641+00:00
-- url     : https://prove2.me/submissions/7a400645-9f28-40ce-8c36-2ac898cc76b2

import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Normalization and single-coordinate marginals of the collision law.
All inverses below use the positive support of the reference state. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {m p : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem solution (μ : V → ℝ) (G : Fin m → ℝ) {K η : ℝ}
    (hK : 0 < K) (hη : 0 ≤ η) (hη' : η < 1) (mass : ∑ y, μ y = 1)
    (marginal : ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j / p) :
    ∑ y, μ y * Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      Real.log 2 * ∑ j, gain p η K⁻¹ (G j) := by
  let a := 1-η
  let v := a+η*((p:ℝ)/K)
  have ha := sub_pos.mpr hη'
  have hv : 0 < v := add_pos_of_pos_of_nonneg ha (mul_nonneg hη (div_nonneg (Nat.cast_nonneg _) hK.le))
  have valEq (y : V) (j : Fin m) : (1-η+η*(if y j=0 then (p:ℝ)/K else 0)) =
      if y j=0 then v else a := by split_ifs <;> simp [a,v]
  have entry (y : V) (j : Fin m) :
      μ y*Real.log (if y j=0 then v else a) =
        μ y*Real.log a + (if y j=0 then μ y else 0)*Real.log (v/a) := by
    by_cases h : y j = 0
    · rw [if_pos h, if_pos h, Real.log_div hv.ne' (show a ≠ 0 from ha.ne')]
      ring
    · rw [if_neg h, if_neg h, zero_mul, add_zero]
  have eq (y : V) : Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      ∑ j, Real.log (if y j=0 then v else a) := by
    simp_rw [valEq]
    exact Real.log_prod (fun j _ => by split_ifs <;> positivity)
  simp_rw [eq, Finset.mul_sum, entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_add_distrib, ←sum_mul, ←sum_mul, mass, one_mul, marginal]
  dsimp only [gain,Real.logb]
  rw [show 1-η+η*(p:ℝ)*K⁻¹ = v by dsimp [v,a]; ring]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rfl
