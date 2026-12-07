-- Prove2me | Theorems.hex_f2.hex_a6.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_exponential_martingale_converges_on_finite_occupation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_exponential_martingale_converges_on_finite_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:23:55.989903+00:00
-- url     : https://prove2.me/theorems/f2a623fa-e85a-5535-b072-39094d921e83
-- title:
--   The actual original exponential martingale converges on finite-occupation paths
-- statement:
--   Stop at each true integer occupation budget. The signed compensator is uniformly bounded independently of physical time; conditional optional sampling and the bounded convergence theorem apply. A finite-occupation path never reaches some integer budget.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_population_exponential_martingale_converges_on_finite_occupation
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x q : Time) (hq : 0 < q) :
    ∃ M : Time → Ω → ℝ,
      (∀ᵐ w ∂Y.law x, ∀ t : Time,
        M t w = (expNegMass q (Y.process t w)).toReal -
          ∫ r in Ioc (0 : ℝ) (t : ℝ), (Y.process r.toNNReal w).toReal *
            (Mechanism.psi T q * Real.exp (-((q : ℝ) * (Y.process r.toNNReal w).toReal)))) ∧
      ∀ᵐ w ∂Y.law x,
        (∫⁻ s in Ici (0 : ℝ), Y.process s.toNNReal w ∂volume) ≠ ⊤ →
        ∃ l : ℝ, Tendsto (fun t : Time => M t w) atTop (𝓝 l) := by sorry
