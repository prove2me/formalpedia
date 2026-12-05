-- Prove2me | Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
-- name    : CapacityGap_SMFiniteTiltPolynomial
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:35.862044+00:00
-- url     : https://prove2.me/theorems/1b072ba7-d721-535d-b0d2-975a0492e467
-- title:
--   The value and derivative of the finite displacement polynomial at zero
-- statement:
--   The value and derivative of the finite displacement polynomial at zero.
--
--   Entries of the orbit correlation with the inverse square root on its support.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltPolynomial.lean

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Definitions.hex_68.hex_b4.Def_CapacityGap_SMFiniteTiltMatrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The value and derivative of the finite displacement polynomial at zero. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix Complex
open scoped Matrix ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y]
local notation "Mat" => Matrix d d ℂ

 def invRoot (x : ℝ) : ℂ := ((Real.sqrt x)⁻¹ : ℝ)
 def logRoot (x : ℝ) : ℝ := Real.log x / 2

/-- Entries of the orbit correlation with the inverse square root on its support. -/
def orbitCoeff (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ) (a : Y × d × d) : ℂ :=
  q * R a.1 a.2.2 a.2.1 *
    (X a.2.1 a.2.2 * Nonadditivity.SMFiniteTilt.invRoot (b a.2.1) * Nonadditivity.SMFiniteTilt.invRoot (b a.2.2))

def orbitExponent (w : Y → ℝ) (b : d → ℝ) (a : Y × d × d) : ℝ :=
  Real.log (w a.1) + Nonadditivity.SMFiniteTilt.logRoot (b a.2.1) + Nonadditivity.SMFiniteTilt.logRoot (b a.2.2)











end Nonadditivity.SMFiniteTilt


