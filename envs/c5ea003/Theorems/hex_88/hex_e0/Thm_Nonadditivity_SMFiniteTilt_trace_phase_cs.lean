-- Prove2me | Theorems.hex_88.hex_e0.Thm_Nonadditivity_SMFiniteTilt_trace_phase_cs
-- name    : Nonadditivity.SMFiniteTilt.trace_phase_cs
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:02.524866+00:00
-- url     : https://prove2.me/theorems/88e0ec81-3df8-5b2c-a696-e968ebf3eb1e
-- title:
--   Arithmetic Cauchy--Schwarz for a bilinear trace against two positive matrices
-- statement:
--   Arithmetic Cauchy--Schwarz for a bilinear trace against two positive matrices.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltMatrix.lean#L26-L56

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_68.hex_b4.Def_CapacityGap_SMFiniteTiltMatrix

/-! Hilbert--Schmidt estimates used to interpolate displaced output states. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

theorem Nonadditivity.SMFiniteTilt.trace_phase_cs (X R D : Mat) (hX : X.PosSemidef) (hR : R.PosSemidef) :
    ‖(X*D*R*D).trace‖ ≤
      ((X*D*R*Dᴴ).trace.re + (X*Dᴴ*R*D).trace.re)/2 := by sorry
