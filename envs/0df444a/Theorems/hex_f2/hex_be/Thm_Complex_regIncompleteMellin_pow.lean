-- Prove2me | Theorems.hex_f2.hex_be.Thm_Complex_regIncompleteMellin_pow
-- name    : Complex.regIncompleteMellin_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:12.107894+00:00
-- url     : https://prove2.me/theorems/f2beb124-aea7-54c1-be1a-81d409ad3575
-- title:
--   Complex: reg Incomplete Mellin pow
-- statement:
--   Mellin transform of the monomial `t ↦ t ^ k`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L160-L183
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L160-L183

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

theorem Complex.regIncompleteMellin_pow {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 < a) (k : ℕ) :
    regIncompleteMellin α a (fun t => (t : ℂ) ^ k) =
      (a : ℂ) ^ (α + k) * (ascPochhammer ℂ k).eval α * (Gamma (α + k + 1))⁻¹ := by sorry
