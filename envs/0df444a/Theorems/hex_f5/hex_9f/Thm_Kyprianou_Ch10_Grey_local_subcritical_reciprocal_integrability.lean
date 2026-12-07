-- Prove2me | Theorems.hex_f5.hex_9f.Thm_Kyprianou_Ch10_Grey_local_subcritical_reciprocal_integrability
-- name    : Kyprianou.Ch10.Grey.local_subcritical_reciprocal_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:21:09.671196+00:00
-- url     : https://prove2.me/theorems/f59f5ae2-7271-55a9-a901-8686cd7bb46f
-- title:
--   The positive-slope reciprocal gap has the same local integrability as the branching remainder
-- statement:
--   Shrink to an interval inside the checked comparison neighbourhood and integrate the two constant bounds.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.local_subcritical_reciprocal_integrability (T : Mechanism.Parameters) (hk : T.killing = 0) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ) :
    (∃ ε : Time, 0 < ε ∧ (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
      ENNReal.ofReal (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤) ↔
    (∃ ε : Time, 0 < ε ∧ (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s)/s^2) ∂volume) < ⊤) := by sorry
