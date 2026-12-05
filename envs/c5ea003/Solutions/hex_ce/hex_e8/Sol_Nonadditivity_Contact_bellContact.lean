-- Prove2me | solution 1 for Nonadditivity.Contact.bellContact
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:16.674381+00:00
-- url     : https://prove2.me/submissions/0cabbd20-6ad2-451d-8f77-4f9a0c3541b2

import Definitions.hex_4d.hex_12.Def_CapacityGap_Contact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The point at which the two individual moment bounds meet the Bell rate. -/
open Nonadditivity
open Nonadditivity.Contact

theorem solution (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let v := u*(1+k*u)/(1+k*u^2)
    binaryKL v u + Real.log (1+k*u^2)/2 + Real.log (1+k*u^2)/2 = v * Real.log (1+k*u) := by
  let v := u*(1+k*u)/(1+k*u^2)
  change binaryKL v u + _ + _ = v * _
  have hD : 0 < 1+k*u^2 := by positivity
  have hK : 0 < 1+k*u := by positivity
  have ha : v/u = (1+k*u)/(1+k*u^2) := by dsimp [v]; field_simp
  have hb : (1-v)/(1-u) = 1/(1+k*u^2) := by
    dsimp [v]
    field_simp [(sub_pos.mpr hu').ne']
    ring
  rw [binaryKL, ha, hb, Real.log_div hK.ne' hD.ne', Real.log_div one_ne_zero hD.ne', Real.log_one]
  ring
