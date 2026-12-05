-- Prove2me | Definitions.hex_98.hex_f6.Def_CapacityGap_MaskCounts
-- name    : CapacityGap_MaskCounts
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:54.471733+00:00
-- url     : https://prove2.me/theorems/98f67312-e0f1-5be1-a5f9-5a87224ce7e4
-- title:
--   Binomial variance and a tail bound for regular coordinate masks
-- statement:
--   Binomial variance and a tail bound for regular coordinate masks.
--   The dimension of a single channel use is the only scale in the estimate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskCounts.lean

import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def indicator (i : Fin m) (b : Mask) : ℝ := if b i then 1 else 0
def count (b : Mask) : ℝ := ∑ i, indicator i b







theorem normalized (v : ℝ) : (∑ b : Mask, ∏ i, bit v (b i)) = 1 := by
  simpa [bit] using Tilt.supportSurvival v (∅:Finset (Fin m))







end Nonadditivity.MaskCounts


