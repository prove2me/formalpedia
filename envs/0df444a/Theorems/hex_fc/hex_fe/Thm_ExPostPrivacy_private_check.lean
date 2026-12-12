-- Prove2me | Theorems.hex_fc.hex_fe.Thm_ExPostPrivacy_private_check
-- name    : ExPostPrivacy.private_check
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:02:05.434415+00:00
-- url     : https://prove2.me/theorems/fcfe52c2-ac24-5752-a539-d561f03dfd2e
-- title:
--   Brownian estimates with a private accuracy check
-- statement:
--   When the cost of the reduced threshold test matches the Brownian mixture envelope $\psi(t_i)$, the full tested report has charge $2\psi(t_i)$ and failure allowance $\beta$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Corollary 5.2, finite deterministic schedule

import Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem private_check {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (D γ β : ℝ) (hD : 0 < D) (hγ : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hf : ∀ x x', adj x x' → square (f x - f x') ≤ D^2)
    (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (k : ℕ) (τ Δ : ℝ) (hΔ : 0 < Δ) (u : Vec d → X → ℝ)
    (hu : ∀ x, Measurable (fun y => u y x))
    (hs : ∀ y x x', adj x x' → |u y x - u y x'| ≤ Δ)
    (l : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath l ν)
    (hl : ∀ i, l.t i = 2*Δ / envelope D γ β (g.t i)) :
    Certified adj (testLaw k (fun x => shifted μ (f x)) u τ l ν)
      (fun y => 2 * envelope D γ β (g.t y.1)) β := by sorry

end ExPostPrivacy
