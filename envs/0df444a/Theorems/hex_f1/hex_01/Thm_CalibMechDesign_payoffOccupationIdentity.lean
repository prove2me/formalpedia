-- Prove2me | Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
-- name    : CalibMechDesign.payoffOccupationIdentity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:21:37.555837+00:00
-- url     : https://prove2.me/theorems/f1014e39-f533-598c-b986-10f04929ca40
-- title:
--   Expected average payoff as a pairing with the occupation measure
-- statement:
--   In a finite dynamic mechanism with a valid strategy and probability laws for the state, types, reports and allocations, the horizon-$T$ expected average payoff satisfies
--   $$\mathbb E[U_T]=\sum_{s,t,a}\nu^T(a,t,s)u(a,t,s).$$
--
--   This identifies the payoff of a limiting occupation measure whenever its coordinates converge.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Section 5, equations (13)–(14), and Appendix C.2.2, equations (C.49)–(C.50).

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem CalibMechDesign.payoffOccupationIdentity {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → S → ℝ) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid) (T : ℕ) :
    avgPayoff ρ f a0 u φ st T =
      ∑ s, ∑ θ, ∑ a, occupation ρ f a0 φ st T a θ s * u a θ s := by sorry
