-- Prove2me | Theorems.hex_ff.hex_c3.Thm_Complex_eq_taylor_add_mellinPeanoRemainder
-- name    : Complex.eq_taylor_add_mellinPeanoRemainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:22.413783+00:00
-- url     : https://prove2.me/theorems/ffc38c56-359b-4109-892a-94ce67674926
-- title:
--   Complex: eq taylor add mellin Peano Remainder
-- statement:
--   The Complex construction uses the eq taylor add mellin Peano Remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L192-L203
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L192-L203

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

theorem Complex.eq_taylor_add_mellinPeanoRemainder {N : ℕ} (hN : 0 < N) {a : ℝ}
    {K : ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    K t = taylorWithinEval K (N - 1) (Icc 0 a) 0 t +
      (t ^ N : ℝ) • mellinPeanoRemainder N a K t := by sorry
