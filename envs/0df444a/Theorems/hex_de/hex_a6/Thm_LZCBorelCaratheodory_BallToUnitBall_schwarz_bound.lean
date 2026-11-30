-- Prove2me | Theorems.hex_de.hex_a6.Thm_LZCBorelCaratheodory_BallToUnitBall_schwarz_bound
-- name    : LZCBorelCaratheodory.BallToUnitBall.schwarz_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:25:25.241801+00:00
-- url     : https://prove2.me/theorems/dea60a2d-6630-5e55-ba24-8e6ccf8c474a
-- title:
--   Ball To Unit Ball: schwarz bound
-- statement:
--   The Schwarz lemma for bundled ball-to-ball functions
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L241-L253
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean#L241-L253

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
open LZCBorelCaratheodory.BallToUnitBall

theorem LZCBorelCaratheodory.BallToUnitBall.schwarz_bound {R : ℝ} (f : BallToUnitBall R) {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    ‖f.toFun z‖ ≤ ‖z‖ / R := by sorry
