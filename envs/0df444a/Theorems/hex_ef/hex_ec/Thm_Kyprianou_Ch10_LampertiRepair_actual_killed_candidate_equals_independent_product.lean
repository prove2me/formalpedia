-- Prove2me | Theorems.hex_ef.hex_ec.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_candidate_equals_independent_product
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_candidate_equals_independent_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:30:56.204309+00:00
-- url     : https://prove2.me/theorems/efecd0d3-8b72-5742-8851-af61d6202f2b
-- title:
--   The actual surviving increment kernel matches the independent product construction
-- statement:
--   The raw exponent adds the killing rate, multiplication by survival cancels it, and negative Laplace uniqueness compares the two increment measures on the whole real line.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Tactic.Ring
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_candidate_equals_independent_product {Ω ξ η : Type} [MeasurableSpace Ω] [MeasurableSpace ξ] [MeasurableSpace η]
    (X : Levy.PositiveJumpPaths Ω) (ζ : Ω → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (Z : Levy.PositiveJumpPaths ξ)
    (Q : Measure η) (κ : η → Mass) (hK : Killing.HasExponentialKilling Q κ T.killing)
    (d : Time)
    (hRaw : ∀ q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path d w))) ∂Z.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) :
    Measure.map (X.path d) ((X.law 0).restrict {w | (d : Mass) < ζ w}) =
      Q {z | (d : Mass) < κ z} • Measure.map (Z.path d) (Z.law 0) := by sorry
