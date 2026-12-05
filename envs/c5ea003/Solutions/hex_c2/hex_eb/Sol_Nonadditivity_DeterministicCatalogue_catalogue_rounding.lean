-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.catalogue_rounding
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:13:44.216671+00:00
-- url     : https://prove2.me/submissions/38581f91-26f8-4b4e-9e87-c0dea391f109

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_1c.hex_0e.Thm_Nonadditivity_DeterministicCatalogue_wide_width_scale

/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix







theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))



















variable (p : ℕ) [Fact p.Prime]






























end Nonadditivity.DeterministicCatalogue

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

theorem solution {p H : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (size : sharpThresholdSize p ≤ 2*H) : QIT.log2 p ≤ ((2*H:ℕ):ℝ)/(4*(p:ℝ)) := by
  let h := sharpHalfWidth p
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have p3 : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos hp])
  have hc : 0 < count p h := (pow_pos (by decide : 0<2) _).trans_le (count_lower p p3 _)
  have sites : 2*h ≤ period p h := Nat.le_mul_of_pos_right _ hc
  have whole : 2*h ≤ 2*H := sites.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans size)
  have scale := (wide_width_scale (p:=p) big (le_refl (2*h))).1
  have fit : (p:ℝ)*(Real.log p)^18 ≤ ((2*H:ℕ):ℝ) := scale.trans (by exact_mod_cast whole)
  have lp : 1 ≤ Real.log (p:ℝ) := by linarith
  have sq := pow_le_pow_right₀ lp (by decide : 2 ≤ 18)
  have l2 := Real.log_two_gt_d9
  change Real.log (p:ℝ)/Real.log 2 ≤ _
  rw [div_le_div_iff₀ (Real.log_pos one_lt_two) (by positivity)]
  have ample : 4*Real.log p ≤ (Real.log p)^18 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right (show 8 ≤ Real.log (p:ℝ) by linarith) (by linarith : 0 ≤ Real.log (p:ℝ))
    nlinarith only [h,sq,mul_nonneg (pow_nonneg (zero_le_one.trans lp) 18)
      (show 0 ≤ Real.log 2-1/2 by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left ample hp.le, mul_le_mul_of_nonneg_right fit (Real.log_pos one_lt_two).le]
