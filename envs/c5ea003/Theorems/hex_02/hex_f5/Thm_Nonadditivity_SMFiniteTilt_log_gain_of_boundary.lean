-- Prove2me | Theorems.hex_02.hex_f5.Thm_Nonadditivity_SMFiniteTilt_log_gain_of_boundary
-- name    : Nonadditivity.SMFiniteTilt.log_gain_of_boundary
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:55.664648+00:00
-- url     : https://prove2.me/theorems/02f575f7-8770-5fd7-aa58-908c98b540fb
-- title:
--   Upper derivative at the left boundary of a finite analytic family
-- statement:
--   Upper derivative at the left boundary of a finite analytic family.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltInterpolation.lean#L25-L55

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A finite interpolation inequality for the weighted displacement measurement.
The hypotheses describe its two boundary norms in the eigenbasis of the masked state. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Complex Complex.HadamardThreeLines Filter
open scoped Topology RealInnerProductSpace

theorem Nonadditivity.SMFiniteTilt.log_gain_of_boundary {I : Type*} [Fintype I] (c : I → ℂ) (t : I → ℝ)
    (h0 : (∑ i, c i) = 1) {gain : ℝ} (hgain : 0 < gain)
    (left : ∀ z : ℂ, z.re = 0 → ‖∑ i, c i * Complex.exp (z*t i)‖ ≤ 1)
    (right : ∀ z : ℂ, z.re = 1 → ‖∑ i, c i * Complex.exp (z*t i)‖ ≤ gain) :
    (∑ i, c i * t i).re ≤ Real.log gain := by sorry
