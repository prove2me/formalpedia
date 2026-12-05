-- Prove2me | Theorems.hex_39.hex_6b.Thm_Nonadditivity_MaskCounts_tail
-- name    : Nonadditivity.MaskCounts.tail
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:46.511285+00:00
-- url     : https://prove2.me/theorems/396bd642-815d-5716-ad8f-2aa9407d641e
-- title:
--   The probability that a Bernoulli mask count differs from its mean by at least $a>0$ is at most its binomial variance divided by $a^2$
-- statement:
--   The probability that a Bernoulli mask count differs from its mean by at least $a>0$ is at most its binomial variance divided by $a^2$.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskCounts.lean#L72-L87

import Definitions.hex_98.hex_f6.Def_CapacityGap_MaskCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/

open Nonadditivity
open Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem Nonadditivity.MaskCounts.tail {v a : ℝ} (hv : v∈Set.Icc 0 1) (ha : 0<a) :
    a^2 * mean (fun b : Mask => if a ≤ |count b-(m:ℝ)*v| then 1 else 0) v ≤ m*v*(1-v) := by sorry
