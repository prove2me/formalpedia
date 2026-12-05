-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.sharp_catalogue_charge
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:14:55.67182+00:00
-- url     : https://prove2.me/submissions/233a26c8-285d-458c-86ab-5a4772a4ab3f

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

noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- The defining lower bound on the square root of the selected width. -/
theorem sharp_width_lower {p b : ℕ} (hb : 2*sharpHalfWidth p ≤ b) :
    128*Real.log p / sharpShortfall p ≤ Real.sqrt b := by
  apply Real.le_sqrt_of_sq_le
  have h := Nat.le_ceil ((128*Real.log p/sharpShortfall p)^2/2)
  have h' : 2*(sharpHalfWidth p:ℝ) ≤ b := by exact_mod_cast hb
  dsimp only [sharpHalfWidth] at h'
  linarith only [h,h']



end Nonadditivity.DeterministicCatalogue

end

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue













theorem wide_shortfall_pos {p : ℕ} (big : 336 ≤ Real.log (p:ℝ)) : 0 < sharpShortfall p := by
  have logPos : 0 < Real.log (p:ℝ) := by linarith
  have hp := (Real.log_pos_iff (Nat.cast_nonneg p)).mp logPos
  dsimp only [sharpShortfall]
  positivity





theorem wide_shortfall_le_one {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpShortfall p ≤ 1 := by
  have ell : 1 ≤ (10^6:ℝ)*Real.log p := by linarith only [big]
  have root : 1 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by
    norm_num; exact_mod_cast (Fact.out : p.Prime).one_le)
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le root (one_le_pow₀ ell)







end Nonadditivity.DeterministicCatalogue

end

/-! Absorb the norm errors and all exceptional input dimensions in the
same finite bound. The good and exceptional site counts partition the input. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

theorem solution {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (width : 2*sharpHalfWidth p ≤ b) {m E R good rate : ℝ}
    (hm : 0 ≤ m) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (fraction : E ≤ (9/Real.sqrt b)*m)
    (passing : good ≤ (m-E)*(R + 2*(4*QIT.log2 p/Real.sqrt b)-sharpShortfall p))
    (allSites : rate ≤ good+2*E*QIT.log2 p) :
    rate+m*sharpShortfall p/2 ≤ m*R := by
  let s := sharpShortfall p
  let L := QIT.log2 p
  let a := Real.sqrt (b:ℝ)
  have l2 := Real.log_pos one_lt_two
  have sPos : 0 < s := wide_shortfall_pos big
  have sp : s ≤ 1 := wide_shortfall_le_one big
  have L1 : 1 ≤ L := by
    change 1 ≤ Real.log (p:ℝ)/Real.log 2
    rw [le_div_iff₀ l2]
    linarith only [big,Real.log_two_lt_d9]
  have aPos : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0<400) (wide_width_scale big width).2.2))
  have profile := (div_le_iff₀ sPos).mp (sharp_width_lower width)
  change 128*Real.log p ≤ a*s at profile
  have charge : 35*L/a ≤ s/2 := by
    rw [div_le_iff₀ aPos]
    change 35*(Real.log p/Real.log 2) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ l2]
    have fit : 35 ≤ (64:ℝ)*Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right fit (le_trans (by norm_num : (0:ℝ)≤336) big),
      mul_le_mul_of_nonneg_right profile l2.le]
  have exceptional : E*(s+2*L) ≤ m*(27*L/a) := by
    calc
      _ ≤ E*(3*L) := mul_le_mul_of_nonneg_left (by linarith only [sp,L1]) hE
      _ ≤ (9/a*m)*(3*L) := mul_le_mul_of_nonneg_right fraction (by linarith only [L1])
      _ = _ := by ring
  have errNonneg : 0 ≤ 4*L/a := div_nonneg (by linarith only [L1]) aPos.le
  change good ≤ (m-E)*(R+2*(4*L/a)-s) at passing
  change rate ≤ good+2*E*L at allSites
  change rate+m*s/2 ≤ m*R
  have missing := mul_nonneg hE errNonneg
  have total := mul_le_mul_of_nonneg_left charge hm
  simp only [div_eq_mul_inv] at passing exceptional missing total
  nlinarith only [allSites,passing,exceptional,mul_nonneg hE hR,missing,total]
