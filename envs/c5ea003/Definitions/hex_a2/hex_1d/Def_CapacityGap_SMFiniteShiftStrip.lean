-- Prove2me | Definitions.hex_a2.hex_1d.Def_CapacityGap_SMFiniteShiftStrip
-- name    : CapacityGap_SMFiniteShiftStrip
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:13.100417+00:00
-- url     : https://prove2.me/theorems/a21d7a0f-0482-506e-9b4a-3c3c65d1f8e0
-- title:
--   A trace derivative at the left edge of a four-factor analytic strip
-- statement:
--   A trace derivative at the left edge of a four-factor analytic strip.
--
--   A finite sum of matrix-valued exponentials on the strip.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteShiftStrip.lean

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A trace derivative at the left edge of a four-factor analytic strip. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Finset
open scoped Matrix

variable {d I : Type*} [Fintype d] [Fintype I]
local notation "Mat" => Matrix d d ℂ

/-- A finite sum of matrix-valued exponentials on the strip. -/
def flow (X : I → Mat) (s : I → ℝ) (z : ℂ) := ∑ i, Complex.exp (z*(s i:ℂ)) • X i



end Nonadditivity.SMFiniteShift


