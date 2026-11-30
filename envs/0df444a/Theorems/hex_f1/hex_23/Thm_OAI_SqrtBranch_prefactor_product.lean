-- Prove2me | Theorems.hex_f1.hex_23.Thm_OAI_SqrtBranch_prefactor_product
-- name    : OAI.SqrtBranch.prefactor_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:46:36.166371+00:00
-- url     : https://prove2.me/theorems/f123f488-430c-4126-b263-7b9d5d1943ed
-- title:
--   Sqrt Branch: prefactor product
-- statement:
--   The Sqrt Branch construction uses the prefactor product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/GaussianFiberMass.lean#L79-L83
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/GaussianFiberMass.lean#L79-L83

import Definitions.hex_87.hex_0e.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianDualLimit
import Definitions.hex_30.hex_d3.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianFiberMass
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open OAI.SqrtBranch
open Complex

theorem OAI.SqrtBranch.prefactor_product {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    (1 / a ^ (1 / 2 : ℂ)) * (1 / (((r : ℂ) / a) ^ (1 / 2 : ℂ))) =
      1 / ((r : ℂ) ^ (1 / 2 : ℂ)) := by sorry
