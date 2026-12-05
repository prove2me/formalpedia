-- Prove2me | Theorems.hex_b3.hex_4e.Thm_Nonadditivity_MaskDerivative_eligible_slope
-- name    : Nonadditivity.MaskDerivative.eligible_slope
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:01.39376+00:00
-- url     : https://prove2.me/theorems/b34ed60c-9e2b-53e9-9eee-b4a66980fdeb
-- title:
--   Expected increment over eligible coordinates, with the probability of
-- statement:
--   Expected increment over eligible coordinates, with the probability of
--   eligibility retained in the normalization. This is equation (5) of the paper.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskDerivative.lean#L125-L159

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

theorem Nonadditivity.MaskDerivative.eligible_slope (f : (I → Bool) → ℝ) (p : ℝ) :
    mean (fun b => ∑ i, if b i then 0 else f (Function.update b i true) - f b) p =
      (1-p) * deriv (mean f) p := by sorry
