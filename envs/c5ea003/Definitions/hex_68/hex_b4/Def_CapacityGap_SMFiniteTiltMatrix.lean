-- Prove2me | Definitions.hex_68.hex_b4.Def_CapacityGap_SMFiniteTiltMatrix
-- name    : CapacityGap_SMFiniteTiltMatrix
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:17.810342+00:00
-- url     : https://prove2.me/theorems/68b414f2-1426-58d2-a262-e0fe307b4f0f
-- title:
--   Hilbert--Schmidt estimates used to interpolate displaced output states
-- statement:
--   Hilbert--Schmidt estimates used to interpolate displaced output states.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltMatrix.lean

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight

/-! Hilbert--Schmidt estimates used to interpolate displaced output states. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

 def hsVec (A : Mat) : EuclideanSpace ℂ (d × d) := toLp 2 (Flagged.bellAmplitude A)









end Nonadditivity.SMFiniteTilt


