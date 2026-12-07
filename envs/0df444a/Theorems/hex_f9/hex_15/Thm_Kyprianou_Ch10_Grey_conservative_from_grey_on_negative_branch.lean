-- Prove2me | Theorems.hex_f9.hex_15.Thm_Kyprianou_Ch10_Grey_conservative_from_grey_on_negative_branch
-- name    : Kyprianou.Ch10.Grey.conservative_from_grey_on_negative_branch
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:21:12.647348+00:00
-- url     : https://prove2.me/theorems/f915b240-fb1b-5698-b029-d3ecd784e8f4
-- title:
--   Grey divergence implies conservativeness on the negative branch
-- statement:
--   Any positive departure of the zero-parameter cumulant would bound all time-to-level reciprocal integrals by that departure time. Directed monotone convergence contradicts Grey divergence. The zero Laplace parameter then detects finite population mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

/-- A uniform bound on all positive lower cutoffs bounds the full
extended integral down to zero. No integrability at zero is assumed. -/

theorem Kyprianou.Ch10.Grey.conservative_from_grey_on_negative_branch {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T)
    (hGrey : GreyNearZeroDivergence T) (ε : ℝ) (hε : 0 < ε)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc 0 ε))
    (hneg : ∀ v ∈ Ioc (0 : ℝ) ε, Mechanism.psi T (Real.toNNReal v) < 0) :
    ConservativePopulation Y := by sorry
