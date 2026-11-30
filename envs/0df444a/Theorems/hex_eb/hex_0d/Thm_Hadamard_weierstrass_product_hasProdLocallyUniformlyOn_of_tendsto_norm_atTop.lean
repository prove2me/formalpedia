-- Prove2me | Theorems.hex_eb.hex_0d.Thm_Hadamard_weierstrass_product_hasProdLocallyUniformlyOn_of_tendsto_norm_atTop
-- name    : Hadamard.weierstrass_product_hasProdLocallyUniformlyOn_of_tendsto_norm_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:42.738088+00:00
-- url     : https://prove2.me/theorems/eb0d088f-dc63-5554-9299-d824457876d1
-- title:
--   Hadamard: weierstrass product has Prod Locally Uniformly On of tendsto norm at Top
-- statement:
--   The Hadamard construction uses the weierstrass product has Prod Locally Uniformly On of tendsto norm at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L2118-L2190
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L2118-L2190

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

theorem Hadamard.weierstrass_product_hasProdLocallyUniformlyOn_of_tendsto_norm_atTop
    (a : ℕ → ℂ) (p : ℕ → ℕ)
    (ha : Tendsto (fun n ↦ ‖a n‖) atTop atTop)
    (hsum : ∀ R : ℝ, 0 < R → Summable (fun n ↦ (R / ‖a n‖) ^ (p n + 1))) :
    HasProdLocallyUniformlyOn (fun n z ↦ weierstrass_E (p n) (z / a n))
      (fun z ↦ ∏' n, weierstrass_E (p n) (z / a n)) (Set.univ : Set ℂ) := by sorry
