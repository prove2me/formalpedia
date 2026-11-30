-- Prove2me | Theorems.hex_ea.hex_66.Thm_Complex_integrableOn_cpow_mul_Icc
-- name    : Complex.integrableOn_cpow_mul_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:26.845786+00:00
-- url     : https://prove2.me/theorems/ea66591d-aa44-5c89-b0f5-2f9725ba66e4
-- title:
--   Complex: integrable On cpow mul Icc
-- statement:
--   Integrability of a continuous integrand against the Mellin kernel on `[0, a]`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L126-L129
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L126-L129

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.integrableOn_cpow_mul_Icc {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 ≤ a)
    {K : ℝ → ℂ} (hK : ContinuousOn K (Icc 0 a)) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (α - 1) * K t) (Icc 0 a) := by sorry
