-- Prove2me | Theorems.hex_ea.hex_41.Thm_CalibMechDesign_trueTypePathLaw
-- name    : CalibMechDesign.trueTypePathLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:57:30.436937+00:00
-- url     : https://prove2.me/theorems/ea417f01-1f46-5816-9f15-99dc61fd1ce6
-- title:
--   True-type histories are i.i.d. under every behavioral response
-- statement:
--   In a finite dynamic mechanism the joint probability of a persistent state $s$ and a given true-type history $(t_i)_{i<T}$ satisfies
--   $$P^T\{s,(t_i)_{i<T}\}=\rho(s)\prod_{i<T}f(t_i).$$
--
--   The identity is uniform over valid reporting and participation strategies, including histories in which the agent has exited.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2, law of play before (C.24), and the type-frequency and participation arguments in Proposition C.1, pp. 56–59.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem CalibMechDesign.trueTypePathLaw {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid) (T : ℕ) (s : S) (θ : Fin T → Θ) :
    playLaw ρ f a0 φ st T {x | x.1 = s ∧ ∀ i, (x.2 i).1 = θ i} =
      ρ {s} * ∏ i, ENNReal.ofReal (f (θ i)) := by sorry
