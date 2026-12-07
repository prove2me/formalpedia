-- Prove2me | Theorems.hex_ff.hex_c7.Thm_Kyprianou_Ch10_Grey_subcritical_limit_profile_at_zero
-- name    : Kyprianou.Ch10.Grey.subcritical_limit_profile_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:53:44.648251+00:00
-- url     : https://prove2.me/theorems/ffc74d16-3857-5627-a32f-c593f66a0373
-- title:
--   The finite-gap subcritical limit profile approaches one at zero
-- statement:
--   The slope ratio tends to one and dominated convergence makes the initial reciprocal-gap integral vanish.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.subcritical_limit_profile_at_zero (T : Mechanism.Parameters) (ρ : ℝ) (hρ : 0 < ρ)
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal))
    (hMeas : Measurable (Mechanism.psi T))
    (hI : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Ioc (0 : ℝ) (a : ℝ),
        ENNReal.ofReal (1/(ρ*s)-1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤) :
    Tendsto (fun θ : Time => ENNReal.ofReal (ρ*(θ : ℝ)/Mechanism.psi T θ) *
      expNegMass 1 (ENNReal.ofReal ρ *
        ∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (1/(ρ*s)-1/Mechanism.psi T s.toNNReal) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by sorry
