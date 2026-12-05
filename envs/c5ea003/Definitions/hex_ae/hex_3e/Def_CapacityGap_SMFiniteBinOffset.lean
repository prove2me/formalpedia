-- Prove2me | Definitions.hex_ae.hex_3e.Def_CapacityGap_SMFiniteBinOffset
-- name    : CapacityGap_SMFiniteBinOffset
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:13.420017+00:00
-- url     : https://prove2.me/theorems/ae3efd7c-643b-5399-b0c4-cce087d1f47c
-- title:
--   Randomly shifted unit intervals for a finite family of spectral pairs
-- statement:
--   Randomly shifted unit intervals for a finite family of spectral pairs.
--
--   Rounding up precisely when the fractional part crosses the shared offset makes the rounded coordinate unbiased on the unit interval.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteBinOffset.lean

import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Randomly shifted unit intervals for a finite family of spectral pairs. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

open MeasureTheory Set

/-- Rounding up precisely when the fractional part crosses the shared offset
makes the rounded coordinate unbiased on the unit interval. -/
def binIndex (u x : ℝ) : ℤ := ⌊x⌋ + if u ≤ Int.fract x then 1 else 0





 abbrev unitI := Set.Ioc (0 : ℝ) 1
 abbrev unitMeasure := (volume : Measure ℝ).restrict Nonadditivity.SMFiniteBin.unitI





 def miss (x y u : ℝ) : ℝ := if binIndex u x = binIndex u y then 0 else 1







end Nonadditivity.SMFiniteBin


