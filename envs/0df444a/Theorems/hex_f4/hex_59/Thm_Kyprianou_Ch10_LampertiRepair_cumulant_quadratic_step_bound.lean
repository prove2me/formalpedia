-- Prove2me | Theorems.hex_f4.hex_59.Thm_Kyprianou_Ch10_LampertiRepair_cumulant_quadratic_step_bound
-- name    : Kyprianou.Ch10.LampertiRepair.cumulant_quadratic_step_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:52:48.70815+00:00
-- url     : https://prove2.me/theorems/f459ceec-e363-5fca-8a6e-508dfa199a01
-- title:
--   The original branching cumulant cannot fall faster than its quadratic upper mechanism bound
-- statement:
--   The cumulant starts at the tested parameter and stays nonnegative. On an interval after its last visit to the initial level the ODE gives the stated uniform downward rate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.cumulant_quadratic_step_bound (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ q : Time, Mechanism.psi T q ≤ C * (1+(q : ℝ)^2))
    (q : Time) (h : ℝ) (hh : 0 ≤ h) :
    (q : ℝ) - C*(1+(q : ℝ)^2)*h ≤ u h q := by sorry
