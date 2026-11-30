-- Prove2me | Theorems.hex_dc.hex_fb.Thm_LiCriterion_not_continuousAt_of_tendsto_norm_atTop
-- name    : LiCriterion.not_continuousAt_of_tendsto_norm_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:45:38.506803+00:00
-- url     : https://prove2.me/theorems/dcfbdce7-ac01-460a-a35a-67a255ca28db
-- title:
--   Li Criterion: not continuous At of tendsto norm at Top
-- statement:
--   The Li Criterion construction uses the not continuous At of tendsto norm at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L44-L75
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L44-L75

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

theorem LiCriterion.not_continuousAt_of_tendsto_norm_atTop (f : ℂ → ℂ) (z0 : ℂ)
    (h : Tendsto (fun z : ℂ => ‖f z‖) (𝓝[≠] z0) atTop) :
    ¬ ContinuousAt f z0 := by sorry
