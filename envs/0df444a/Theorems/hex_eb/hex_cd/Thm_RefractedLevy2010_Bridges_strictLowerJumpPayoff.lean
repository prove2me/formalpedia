-- Prove2me | Theorems.hex_eb.hex_cd.Thm_RefractedLevy2010_Bridges_strictLowerJumpPayoff
-- name    : RefractedLevy2010.Bridges.strictLowerJumpPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:21.960795+00:00
-- url     : https://prove2.me/theorems/ebcd5f37-fc00-5fc4-998b-202032842e1b
-- title:
--   Jump counting recovers the exact lower-ruin landing payoff
-- statement:
--   At most one jump can land strictly below zero at or before the ruin clock; count the singleton exactly.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.strictLowerJumpPayoff {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h0 : 0 ≤ U 0 ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (L : ℝ≥0 → ℝ) (hLm : Measurable L)
    (Δ : ℝ≥0 → ℝ) (hΔm : Measurable Δ)
    (hLval : ∀ t > 0, L t = leftValue U t ω)
    (hΔ : ∀ t > 0, L t+Δ t = U t ω)
    (T : ℝ≥0∞) (q : ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    let NX : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Δ t ≠ 0}).map (fun t => (t,Δ t)))
    let l := lower U 0 ω
    (∫⁻ p, if (p.1 : ℝ≥0∞) ≤ T ∧ (p.1 : ℝ≥0∞) ≤ l ∧ L p.1+p.2 < 0 then
      ENNReal.ofReal (Real.exp (-q*(p.1 : ℝ))*f (L p.1+p.2)*g (L p.1)) else 0 ∂NX) =
      if l ≤ (T : ℝ≥0∞) ∧ l < ⊤ ∧ U l.toNNReal ω < 0 then
        ENNReal.ofReal (Real.exp (-q * l.toReal)*f (U l.toNNReal ω)*g (L l.toNNReal)) else 0  := by sorry
