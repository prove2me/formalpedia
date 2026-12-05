-- Prove2me | Theorems.hex_1e.hex_01.Thm_Nonadditivity_MaskDerivative_mean_union
-- name    : Nonadditivity.MaskDerivative.mean_union
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:07.68761+00:00
-- url     : https://prove2.me/theorems/1e01bb13-c1ea-507c-a8e2-db09ca7f0a6d
-- title:
--   Marginalizing a second, independent, Bernoulli mask sends the retention
-- statement:
--   Marginalizing a second, independent, Bernoulli mask sends the retention
--   probability to p+(1-p)q. There is no independence assumption on f.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskDerivative.lean#L92-L123

import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
open Nonadditivity
open Nonadditivity.MaskDerivative
open Finset


variable {I : Type*} [Fintype I] [DecidableEq I]

theorem Nonadditivity.MaskDerivative.mean_union (f : (I → Bool) → ℝ) (p q : ℝ) :
    mean (fun b => mean (fun c => f (fun i => b i || c i)) q) p =
      mean f (p+(1-p)*q) := by sorry
