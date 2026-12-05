-- Prove2me | Theorems.hex_70.hex_56.Thm_Nonadditivity_QualitativeParameters_wide_channel_parameters
-- name    : Nonadditivity.QualitativeParameters.wide_channel_parameters
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:01.765087+00:00
-- url     : https://prove2.me/theorems/7056cf04-e9a6-5b1c-bbd4-784a2298802d
-- title:
--   The floor of the square root changes the retention and Bell slope by the
-- statement:
--   The floor of the square root changes the retention and Bell slope by the
--   small relative errors used in the finite entropy calculation.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QualitativeWideParameters.lean#L75-L111

import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Contact parameters for the range of primes in the revised Letter. -/

open Nonadditivity
open Nonadditivity.QualitativeParameters

theorem Nonadditivity.QualitativeParameters.wide_channel_parameters {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    1/2 ≤ Q.l ∧ Q.l ≤ 0.5001 ∧ Q.theta ≤ 0.501*Q.L ∧ 0.999*Real.sqrt p ≤ Q.root := by sorry
