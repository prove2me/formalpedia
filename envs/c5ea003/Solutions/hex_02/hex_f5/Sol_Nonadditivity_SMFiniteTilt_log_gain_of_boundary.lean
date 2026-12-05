-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.log_gain_of_boundary
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:03.31148+00:00
-- url     : https://prove2.me/submissions/b0e85391-48c4-4d16-aaea-35cd8a9bd8c9

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A finite interpolation inequality for the weighted displacement measurement.
The hypotheses describe its two boundary norms in the eigenbasis of the masked state. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Complex Complex.HadamardThreeLines Filter
open scoped Topology RealInnerProductSpace

/-- A complex exponential polynomial is uniformly bounded on the closed unit strip. -/
private theorem strip_bounded {I : Type*} [Fintype I] (c : I → ℂ) (t : I → ℝ) :
    BddAbove ((norm ∘ (fun z : ℂ => ∑ i, c i * Complex.exp (z * t i))) ''
      verticalClosedStrip 0 1) := by
  refine ⟨∑ i, ‖c i‖ * Real.exp |t i|, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hmul := mul_le_mul_of_nonneg_right (hz.2 : z.re ≤ 1) (abs_nonneg (t i))
  have h := mul_le_mul_of_nonneg_left (le_abs_self (t i)) (hz.1 : 0 ≤ z.re)
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)



end Nonadditivity.SMFiniteTilt

end

/-! A finite interpolation inequality for the weighted displacement measurement.
The hypotheses describe its two boundary norms in the eigenbasis of the masked state. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Complex Complex.HadamardThreeLines Filter
open scoped Topology RealInnerProductSpace

theorem solution {I : Type*} [Fintype I] (c : I → ℂ) (t : I → ℝ)
    (h0 : (∑ i, c i) = 1) {gain : ℝ} (hgain : 0 < gain)
    (left : ∀ z : ℂ, z.re = 0 → ‖∑ i, c i * Complex.exp (z*t i)‖ ≤ 1)
    (right : ∀ z : ℂ, z.re = 1 → ‖∑ i, c i * Complex.exp (z*t i)‖ ≤ gain) :
    (∑ i, c i * t i).re ≤ Real.log gain := by
  let f (z : ℂ) := ∑ i, c i * Complex.exp (z*t i)
  have diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have interp (x : ℝ) (hx : x ∈ Set.Icc 0 1) : (f x).re ≤ Real.exp (x * Real.log gain) := by
    have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (x:ℂ)) hx
      diff.diffContOnCl (strip_bounded c t) (fun z hz => left z hz) (fun z hz => right z hz)
    rw [Real.one_rpow,one_mul,Real.rpow_def_of_pos hgain,mul_comm] at h
    exact (Complex.re_le_norm _).trans h
  have df : HasDerivAt f (∑ i, c i*t i) (0:ℂ) := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const (t i:ℂ)).cexp.const_mul (c i))
  have dg := ((hasDerivAt_id (0:ℝ)).mul_const (Real.log gain)).exp
  have df' := df.real_of_complex
  simp only [id_eq,zero_mul,Real.exp_zero,one_mul] at dg
  change HasDerivAt (fun x : ℝ => (f x).re) _ 0 at df'
  have diff' := (df'.sub dg).tendsto_slope_zero_right
  have rightSlope : ∀ᶠ x : ℝ in 𝓝[>] 0,
      x⁻¹ • (((fun y : ℝ => (f y).re - Real.exp (y * Real.log gain)) (0+x)) -
        ((fun y : ℝ => (f y).re - Real.exp (y * Real.log gain)) 0)) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx hx'
    have h := interp x ⟨le_of_lt hx,hx'⟩
    have f0 : f 0 = 1 := by simpa [f] using h0
    simpa only [zero_add,zero_mul,Real.exp_zero,Complex.ofReal_zero,f0,Complex.one_re,sub_self,sub_zero,smul_eq_mul]
      using (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hx)) (sub_nonpos.mpr h))
  exact sub_nonpos.mp (le_of_tendsto diff' rightSlope)
