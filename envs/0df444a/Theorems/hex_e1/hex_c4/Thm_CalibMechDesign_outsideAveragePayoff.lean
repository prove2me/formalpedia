-- Prove2me | Theorems.hex_e1.hex_c4.Thm_CalibMechDesign_outsideAveragePayoff
-- name    : CalibMechDesign.outsideAveragePayoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:07:00.159754+00:00
-- url     : https://prove2.me/theorems/e1c43e82-b969-555d-8a3f-3638a1c2bd82
-- title:
--   The payoff of permanent nonparticipation
-- statement:
--   In a finite dynamic mechanism with independent type draws, if the agent never enters, her payoff for every positive horizon is
--   $$E[U_T]=\sum_s\rho(s)\sum_\theta f(\theta)u(a_\varnothing,\theta,s).$$
--   The same formula holds for every behavioral response if all kernels assign the outside allocation with certainty. It gives the participation benchmark for a continuation after disclosure.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, ex ante individual rationality, and Appendix C.2.2, Proposition C.1, permanent exit construction.

import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Filter Topology

theorem CalibMechDesign.outsideAveragePayoff {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → S → ℝ) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (h0 : (∀ t x, st.p t x = 0) ∨ (∀ t x, φ.κ t x = Measure.dirac a0)) (T : ℕ) (hT : 0 < T) :
    avgPayoff ρ f a0 u φ st T = ∑ s, (ρ {s}).toReal * ∑ t, f t * u a0 t s := by sorry
