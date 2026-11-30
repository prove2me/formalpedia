-- Prove2me | Theorems.hex_ef.hex_42.Thm_Hadamard_order_formula
-- name    : Hadamard.order_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:26:33.806025+00:00
-- url     : https://prove2.me/theorems/ef42f050-58c7-4bf0-a49d-169900f4e66d
-- title:
--   Hadamard: order formula
-- statement:
--   **Lemma 1.2**: Order formula using log log M(f,r)
--
--   Lemma 1.2. Let f be an entire function of finite order.
--     ρ(f) = lim sup_{R→∞,r≥R} (loglogM(f,r))/log(r)
--   where M(f,r) = max_{|z|=r} |f(z)|.
--
--   Proof. If f is finite order,
--     M(f,r) ≤ exp(r^ρ₀)
--   ⟹ log M(f,r) ≤ r^ρ₀
--   ⟹ log log M(f,r) ≤ ρ₀ log(r)
--
--   So we have lim_{R→∞} lim_{r≥R} (loglogM(f,r))/log r ≤ ρ₀.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L581-L587
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L581-L587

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

theorem Hadamard.order_formula (f : ℂ → ℂ) (_hf : hasFiniteOrder f) :
  order f = Filter.limsup (fun r : ℝ =>
    if r > 0 ∧ maxModulus f r > 1 then
      Real.log (Real.log (maxModulus f r)) / Real.log r
    else 0) Filter.atTop := by sorry
