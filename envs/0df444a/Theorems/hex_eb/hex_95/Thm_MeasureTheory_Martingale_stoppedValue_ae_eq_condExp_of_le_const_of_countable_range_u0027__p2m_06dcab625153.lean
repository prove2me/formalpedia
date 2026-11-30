-- Prove2me | Theorems.hex_eb.hex_95.Thm_MeasureTheory_Martingale_stoppedValue_ae_eq_condExp_of_le_const_of_countable_range_u0027__p2m_06dcab625153
-- name    : MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range_u0027__p2m_06dcab625153
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:45:40.360803+00:00
-- url     : https://prove2.me/theorems/eb954fde-dde1-43a5-bb7c-e102817a8836
-- title:
--   Measure Theory Martingale: stopped Value ae eq cond Exp of le const of countable range
-- statement:
--   The source theorem `MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L53-L88

import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range_u0027__p2m_06dcab625153
    {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] {τ : Ω → WithTop ι} {f : ι → Ω → E} {n : ι}
    (h : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ x, τ x ≤ n)
    (h_countable_range : (Set.range τ).Countable)
    [SigmaFinite (μ.trim (hτ.measurableSpace_le_of_le hτ_le))] :
    stoppedValue f τ =ᵐ[μ] μ[f n | hτ.measurableSpace] := by sorry
