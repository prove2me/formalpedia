-- Prove2me | Theorems.hex_18.hex_89.Thm_Nonadditivity_SMFiniteBin_exists_bin_offset
-- name    : Nonadditivity.SMFiniteBin.exists_bin_offset
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:23:42.529919+00:00
-- url     : https://prove2.me/theorems/1889c28d-2ca7-528b-80f3-63e9728451bd
-- title:
--   The common offset cuts pairs of positive weight with total probability
-- statement:
--   The common offset cuts pairs of positive weight with total probability
--   at most their mean clipped distance, without a discretization error.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteBinOffset.lean#L106-L122

import Definitions.hex_ae.hex_3e.Def_CapacityGap_SMFiniteBinOffset
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Randomly shifted unit intervals for a finite family of spectral pairs. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin

open MeasureTheory Set

theorem Nonadditivity.SMFiniteBin.exists_bin_offset {I : Type*} [Fintype I] (w x y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑ i, w i * (if binIndex u (x i) = binIndex u (y i) then 0 else 1)) ≤
        ∑ i, w i * min |x i-y i| 1 := by sorry
