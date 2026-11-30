-- Prove2me | Theorems.hex_e0.hex_38.Thm_Kyprianou_Ch05_limitingJumpMeasureIntegralV1
-- name    : Kyprianou.Ch05.limitingJumpMeasureIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:42:15.791782+00:00
-- url     : https://prove2.me/theorems/e038b5ed-abe0-50a6-8e9b-f414dc3e2890
-- title:
--   Integrate bounded continuous tests against the limiting jump measure
-- statement:
--   The integral of a bounded continuous test against the finite limiting jump pushforward equals the iterated integral over undershoots and positive jump sizes.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.limitingJumpMeasureIntegralV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMass : (volume.prod Pi) {p : Real × Real | 0 < p.1 ∧ p.1 < p.2} < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ p, f p ∂(Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2}))) =
      ∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume := by sorry
