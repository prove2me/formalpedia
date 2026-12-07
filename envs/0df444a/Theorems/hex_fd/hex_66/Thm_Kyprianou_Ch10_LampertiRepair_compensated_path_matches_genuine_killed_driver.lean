-- Prove2me | Theorems.hex_fd.hex_66.Thm_Kyprianou_Ch10_LampertiRepair_compensated_path_matches_genuine_killed_driver
-- name    : Kyprianou.Ch10.LampertiRepair.compensated_path_matches_genuine_killed_driver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:23:18.534479+00:00
-- url     : https://prove2.me/theorems/fd661ada-b207-5c35-9825-09debb97b39e
-- title:
--   The compensated path tests identify the whole actual independently killed driver law
-- statement:
--   Use the genuine surviving increments and the same deterministic starting value at both paths, then apply chronological prefix uniqueness to the encoded paths.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.compensated_path_matches_genuine_killed_driver {Ω ξ η Γ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace η] [MeasurableSpace Γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Time → Ω → ℝ × ℝ)
    (hV : Measurable (fun u : Time × Ω => V u.1 u.2))
    (hMark : ∀ t w, (V t w).2 = 0 ∨ V t w = (0,1))
    (hSurv : ∀ a b : Time, a ≤ b → {w | (V b w).2 = 0} ⊆ {w | (V a w).2 = 0})
    (X : Levy.PositiveJumpPaths ξ) (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (Z : Levy.PositiveJumpPaths η) (hZ : Levy.HasLevyLaw Z)
    (Q : Measure Γ) [IsProbabilityMeasure Q] (κ : Γ → Mass) (hκ : Measurable κ)
    (hKill : Killing.HasExponentialKilling Q κ T.killing)
    (hRaw : ∀ d q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path d w))) ∂Z.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))))
    (x : ℝ) (hStart : ∀ᵐ w ∂P, V 0 w = (x,0))
    (hWork : ∀ (a q : Time), 0 < q → ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap
        (fun w : Ω => fun i : {i : Time // i ≤ a} => V i.1 w) inferInstance] A →
      let H (u : ℝ × Ω) :=
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
      (∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict A))) ∧
      (∀ t : ℝ, Integrable (fun w => H (t,w)) (P.restrict A)) ∧
      (∀ s ≥ (a : ℝ),
        (∫ w in A, H (s,w) - Mechanism.psi T q * (∫ t in (a : ℝ)..s, H (t,w)) ∂P) =
          ∫ w in A, H (a,w) ∂P)) :
    P.map (fun w t => V t w) = ((Z.law x).prod Q).map (fun p (t : Time) =>
      if (t : Mass) < κ p.2 then (Z.path t p.1,0) else (0,1)) := by
  sorry
