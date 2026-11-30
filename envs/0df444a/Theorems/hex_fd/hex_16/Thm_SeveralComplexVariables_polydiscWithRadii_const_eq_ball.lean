-- Prove2me | Theorems.hex_fd.hex_16.Thm_SeveralComplexVariables_polydiscWithRadii_const_eq_ball
-- name    : SeveralComplexVariables.polydiscWithRadii_const_eq_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:06.793228+00:00
-- url     : https://prove2.me/theorems/fd164e60-0689-43fb-b051-2ac0a2bed8a6
-- title:
--   Several Complex Variables: polydisc With Radii const eq ball
-- statement:
--   In finite coordinates, equal positive radii give the open ball for the supremum norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L75-L77
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L75-L77

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.polydiscWithRadii_const_eq_ball {ι : Type*} [Fintype ι] (c : ι → ℂ)
    {R : ℝ} (hR : 0 < R) : polydiscWithRadii c (fun _ => R) = ball c R := by sorry
