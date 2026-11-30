-- Prove2me | Theorems.hex_f7.hex_de.Thm_Hadamard_jensen_formula
-- name    : Hadamard.jensen_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:29:32.29687+00:00
-- url     : https://prove2.me/theorems/f7dedc11-5f5f-596d-9c98-c7504f48fd74
-- title:
--   Hadamard: jensen formula
-- statement:
--   The Hadamard construction uses the jensen formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1383-L1529
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1383-L1529

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard

theorem Hadamard.jensen_formula (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (_h_holo : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    (_h_nozeros_boundary : ∀ z : ℂ, ‖z‖ = R → f z ≠ 0)
    (h_nonzero_0 : f 0 ≠ 0)
    (zeros : Finset ℂ) (h_zeros : ∀ a ∈ zeros, f a = 0 ∧ ‖a‖ < R)
      -- Existence of a holomorphic logarithm for the modified function F on the closed disk
      (h_logF : ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) ∧
        (∀ z : ℂ, ‖z‖ ≤ R →
          (f z) * (∏ a ∈ zeros, ((R : ℂ)^2 - (conj a) * z) / ((R : ℂ) * (z - a)))
            = Complex.exp (g z))) :
  Real.log ‖f 0‖ =
    -∑ a ∈ zeros, Real.log (R / ‖a‖) +
    Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R := by sorry
