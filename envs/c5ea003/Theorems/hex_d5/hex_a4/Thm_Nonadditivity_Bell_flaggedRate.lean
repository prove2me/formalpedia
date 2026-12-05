-- Prove2me | Theorems.hex_d5.hex_a4.Thm_Nonadditivity_Bell_flaggedRate
-- name    : Nonadditivity.Bell.flaggedRate
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:17.369397+00:00
-- url     : https://prove2.me/theorems/d5a4da2b-056e-57f9-a285-4a2d44f02de6
-- title:
--   Conditional entropy deficit, averaged over Bernoulli masks, for uniform Bell labels
-- statement:
--   Conditional entropy deficit, averaged over Bernoulli masks, for uniform Bell labels.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Bell.lean#L63-L96

import Definitions.hex_b6.hex_03.Def_CapacityGap_Bell
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
open Nonadditivity
open Nonadditivity.Bell

open Finset

theorem Nonadditivity.Bell.flaggedRate {m p h : ℕ} [NeZero p] (hh : 0 < h) (retention : ℝ)
    (H : Fin m → Finset (ZMod p)) (hc : ∀ i, (H i).card = h) :
    (∑ b : Fin m → Bool, (∏ i, if b i then retention else 1-retention) *
      (Real.log ((p:ℝ)^m) -
       Real.log ((Fintype.piFinset (fun i => if b i then H i else Finset.univ)).card : ℝ))) =
    (m:ℝ) * retention * Real.log ((p:ℝ)/h) := by sorry
