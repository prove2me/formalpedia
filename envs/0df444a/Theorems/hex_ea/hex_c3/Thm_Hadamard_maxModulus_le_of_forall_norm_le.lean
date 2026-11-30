-- Prove2me | Theorems.hex_ea.hex_c3.Thm_Hadamard_maxModulus_le_of_forall_norm_le
-- name    : Hadamard.maxModulus_le_of_forall_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:38.173266+00:00
-- url     : https://prove2.me/theorems/eac3484e-3c8f-498c-971d-314d180718a4
-- title:
--   Hadamard: max Modulus le of forall norm le
-- statement:
--   If all pointwise values on the circle `‖z‖ = r` are bounded by `A`,
--   then `maxModulus f r ≤ A`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L95-L105
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L95-L105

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

theorem Hadamard.maxModulus_le_of_forall_norm_le (f : ℂ → ℂ) (_hf : Continuous f) {r A : ℝ} (hr : 0 ≤ r)
    (hA : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ A) : maxModulus f r ≤ A := by sorry
