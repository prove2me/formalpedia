-- Prove2me | Theorems.hex_f8.hex_26.Thm_LiCriterion_tendsto_norm_logDeriv_of_analyticAt_of_eq_zero
-- name    : LiCriterion.tendsto_norm_logDeriv_of_analyticAt_of_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:17:06.619782+00:00
-- url     : https://prove2.me/theorems/f8262876-b840-5ce5-bddf-e4811410ca3b
-- title:
--   Li Criterion: tendsto norm log Deriv of analytic At of eq zero
-- statement:
--   At a nontrivial zero of an analytic function, the logarithmic derivative has unbounded norm.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L143-L260
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L143-L260

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion

theorem LiCriterion.tendsto_norm_logDeriv_of_analyticAt_of_eq_zero {f : ℂ → ℂ} {z0 : ℂ}
    (hf : AnalyticAt ℂ f z0) (hf0 : f z0 = 0) (hne : ¬ (∀ᶠ z in 𝓝 z0, f z = 0)) :
    Tendsto (fun z => ‖_root_.logDeriv f z‖) (𝓝[≠] z0) atTop := by sorry
