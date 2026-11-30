-- Prove2me | Theorems.hex_fb.hex_2e.Thm_Complex_integral_norm_betaKernel_scaled
-- name    : Complex.integral_norm_betaKernel_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:06.825547+00:00
-- url     : https://prove2.me/theorems/fb2ee047-d925-4738-b082-0787ca6d77a6
-- title:
--   Complex: integral norm beta Kernel scaled
-- statement:
--   Scaling identity for the `L¹` norm of the complex Beta kernel.  Unlike integrability of the
--   kernel, this pointwise change-of-scale identity needs no conditions on the real parts of the
--   parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L79-L124
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L79-L124

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Complex

theorem Complex.integral_norm_betaKernel_scaled (u v : ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..a, ‖(t : ℂ) ^ (u - 1) * ((a : ℂ) - t) ^ (v - 1)‖ =
      a ^ (u.re + v.re - 1) *
        ∫ t in (0 : ℝ)..1, ‖(t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ := by sorry
