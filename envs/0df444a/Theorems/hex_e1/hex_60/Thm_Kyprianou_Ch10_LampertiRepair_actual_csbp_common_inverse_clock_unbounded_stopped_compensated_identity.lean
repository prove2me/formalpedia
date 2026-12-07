-- Prove2me | Theorems.hex_e1.hex_60.Thm_Kyprianou_Ch10_LampertiRepair_actual_csbp_common_inverse_clock_unbounded_stopped_compensated_identity
-- name    : Kyprianou.Ch10.LampertiRepair.actual_csbp_common_inverse_clock_unbounded_stopped_compensated_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:25:18.403622+00:00
-- url     : https://prove2.me/theorems/e160f94b-ff7b-56ca-9728-5758841000d7
-- title:
--   One actual inverse occupation clock works for every exponential test
-- statement:
--   Choose the genuinely ordered population inverse stopping family before the Laplace parameter. Extended optional sampling gives the entire compensated identity on that same family for every strictly positive parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_csbp_common_inverse_clock_unbounded_stopped_compensated_identity
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) :
    ∃ (F : Filtration Time m) (θ : Mass → Ω → Mass)
      (hθ : ∀ a, IsStoppingTime F.rightCont (θ a)),
      (∀ a, F a = naturalPast Y a) ∧
      (∀ᵐ w ∂Y.law x, ∀ a, θ a w = Clock.inverse (Clock.occupation Y.process w) a) ∧
      (∀ w, Monotone (fun a => θ a w)) ∧
      ∀ q : Time, 0 < q → ∃ R : Time → Ω → ℝ,
      (∀ᵐ w ∂Y.law x, ∀ a : Time,
        let K (r : ℝ) := (Y.process r.toNNReal w).toReal *
          (Mechanism.psi T q * Real.exp (-((q : ℝ) * (Y.process r.toNNReal w).toReal)))
        R a w = if θ a w = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
          (expNegMass q (Y.process (θ a w).toNNReal w)).toReal -
            ∫ r in Ioc (0 : ℝ) (θ a w).toReal, K r) ∧
      ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[(hθ (a : Mass)).measurableSpace] A →
        (∫ w in A, R a w ∂Y.law x) = ∫ w in A, R b w ∂Y.law x := by sorry
