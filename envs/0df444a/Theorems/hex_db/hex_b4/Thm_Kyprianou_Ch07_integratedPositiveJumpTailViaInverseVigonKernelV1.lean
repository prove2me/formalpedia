-- Prove2me | Theorems.hex_db.hex_b4.Thm_Kyprianou_Ch07_integratedPositiveJumpTailViaInverseVigonKernelV1
-- name    : Kyprianou.Ch07.integratedPositiveJumpTailViaInverseVigonKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:20:06.25757+00:00
-- url     : https://prove2.me/theorems/dbb40a9e-46b1-51d9-942b-7113d67f418b
-- title:
--   Integrated truncated ladder height from the inverse Vigon tail kernel
-- statement:
--   Let Π, ΠH and U be s-finite Borel measures on the real line. Assume the inverse-Vigon tail identity ΠH((u,∞)) = ∫_{[0,∞)} Π((u+z,∞)) U(dz) for every u>0. For any real x, the integral of the positive part of min(x,h) against ΠH equals ∫ Π(dt) ∫_{(0,min(x,t))} U([0,t−u)) du, in extended nonnegative reals. This is a consequence of the tail identity, not a construction of the ladder processes.
-- source:
--   Tonelli consequence of Vigon inverse ladder jump tail identity (Kyprianou, 2006, Theorem 7.8); used in Doney, 2007, §6.2.

import Theorems.hex_b2.hex_71.Thm_AvramDividend_Classical_excursion_ladder_tail_tonelli_formula
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Kyprianou.Ch07

/-- A conditional inverse-Vigon tail law identifies the integrated truncated
height moment with the double kernel involving the half-open renewal band. -/
theorem integratedPositiveJumpTailViaInverseVigonKernelV1
    (Pi PiH U : Measure ℝ) [SFinite Pi] [SFinite PiH] [SFinite U] (x : ℝ)
    (hV : ∀ u : ℝ, 0 < u →
      PiH (Ioi u) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (u + z)) ∂U) :
    (∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH) =
      ∫⁻ t : ℝ, (∫⁻ u : ℝ in Ioo 0 (min x t),
        U (Ico 0 (t-u)) ∂volume) ∂Pi := by
  sorry

end Kyprianou.Ch07
