-- Prove2me | Theorems.hex_ed.hex_bf.Thm_ExPostPrivacy_above_threshold
-- name    : ExPostPrivacy.above_threshold
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:52:59.531784+00:00
-- url     : https://prove2.me/theorems/edbf45c3-f33b-585a-bb1f-4b2105fc2f9f
-- title:
--   Interactive and reduced threshold tests
-- statement:
--   For a simultaneous prefix charge $e_i$ with failure allowance $\beta$, testing a score of sensitivity $D$ at threshold scale $s_i$ costs an additional $2D/s_i$ at the reported index.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 Lemma 2.8, Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 5.1, finite deterministic schedule

import Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem above_threshold {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Y)) (e : ℕ → ℝ) (β : ℝ)
    (hp : PrefixBound adj M e β) (k : ℕ) (τ D : ℝ) (hD : 0 < D)
    (u : Y → X → ℝ) (hu : ∀ x, Measurable (fun y => u y x))
    (hs : ∀ y x x', adj x x' → |u y x - u y x'| ≤ D)
    (g : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath g ν) :
    Certified adj (testLaw k M u τ g ν) (fun y => e y.1 + 2*D / g.t y.1) β := by sorry

end ExPostPrivacy
