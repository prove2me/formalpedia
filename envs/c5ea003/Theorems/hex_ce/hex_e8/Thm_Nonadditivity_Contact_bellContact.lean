-- Prove2me | Theorems.hex_ce.hex_e8.Thm_Nonadditivity_Contact_bellContact
-- name    : Nonadditivity.Contact.bellContact
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:12.349+00:00
-- url     : https://prove2.me/theorems/cee8d71c-620c-5138-81b6-46467d0a2d00
-- title:
--   At the optimum the two individual ceiling terms add exactly to the Bell
-- statement:
--   At the optimum the two individual ceiling terms add exactly to the Bell
--   rate per coordinate. A strict gap requires extra information on an individual
--   channel.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Contact.lean#L51-L67

import Definitions.hex_4d.hex_12.Def_CapacityGap_Contact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The point at which the two individual moment bounds meet the Bell rate. -/
open Nonadditivity
open Nonadditivity.Contact

theorem Nonadditivity.Contact.bellContact (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let v := u*(1+k*u)/(1+k*u^2)
    binaryKL v u + Real.log (1+k*u^2)/2 + Real.log (1+k*u^2)/2 = v * Real.log (1+k*u) := by sorry
