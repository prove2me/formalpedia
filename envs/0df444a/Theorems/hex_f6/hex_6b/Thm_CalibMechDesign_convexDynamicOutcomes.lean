-- Prove2me | Theorems.hex_f6.hex_6b.Thm_CalibMechDesign_convexDynamicOutcomes
-- name    : CalibMechDesign.convexDynamicOutcomes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:54:24.938608+00:00
-- url     : https://prove2.me/theorems/f66b08c0-fb0b-52c6-9dbc-46ef94955e2d
-- title:
--   Convexity of dynamically implementable prior-outcome pairs
-- statement:
--   Fix the type distribution, payoff and outside allocation in a finite dynamic mechanism. If prior-outcome pairs $(p_0,v_0)$ and $(p_1,v_1)$ admit dynamic implementations, then for $0\le\lambda\le1$ so does
--   $$\big(\lambda p_0+(1-\lambda)p_1,\;\lambda v_0+(1-\lambda)v_1\big).$$
--
--   The experiment selecting the continuation may depend on the state. This permits mixtures across different continuation priors.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Step 3, pp. 59–60. Binary public disclosure and continuation argument, with arbitrary implementable continuations.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign Filter Topology

theorem CalibMechDesign.convexDynamicOutcomes {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (u : A → Θ → Ω → ℝ) (a0 : A) :
    Convex ℝ {z : (Ω → ℝ) × (A → Θ → Ω → ℝ) | z.1 ∈ stdSimplex ℝ Ω ∧
      ∃ φ : DynMech Ω Θ A, DynImplements (priorMeasure z.1) f u a0 φ z.2} := by sorry
