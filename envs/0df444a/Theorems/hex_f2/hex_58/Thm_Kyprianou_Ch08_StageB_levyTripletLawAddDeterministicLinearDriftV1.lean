-- Prove2me | Theorems.hex_f2.hex_58.Thm_Kyprianou_Ch08_StageB_levyTripletLawAddDeterministicLinearDriftV1
-- name    : Kyprianou.Ch08.StageB.levyTripletLawAddDeterministicLinearDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:20.313568+00:00
-- url     : https://prove2.me/theorems/f2580143-1335-51e4-810d-0b3447201148
-- title:
--   Levy Triplet Law Add Deterministic Linear Drift
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.levyTripletLawAddDeterministicLinearDriftV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (T : LevyKhintchineTriple)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ))
    (c : ℝ) (t : ℝ≥0) (ξ : ℝ) :
    charFun (P.map (fun w => X t w + c*(t : ℝ))) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent {T with drift := T.drift+c} ξ) := by sorry
