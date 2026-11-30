-- Prove2me | Theorems.hex_ea.hex_08.Thm_Hadamard_deriv_weierstrass_E_at_one_ne_zero
-- name    : Hadamard.deriv_weierstrass_E_at_one_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:56:55.165361+00:00
-- url     : https://prove2.me/theorems/ea08833e-06fd-5458-a5c1-095468d2cb4d
-- title:
--   Hadamard: deriv weierstrass E at one ne zero
-- statement:
--   `E_p'(1) ≠ 0` for all `p`.
--
--   Concretely, `E_p'(1) = -exp(H_p)` where `H_p = ∑_{k=1}^p 1/k` (the `p`-th
--   harmonic number), which is nonzero since `exp` never vanishes.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L473-L502
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L473-L502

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

theorem Hadamard.deriv_weierstrass_E_at_one_ne_zero (p : ℕ) :
    deriv (weierstrass_E p) (1 : ℂ) ≠ 0 := by sorry
