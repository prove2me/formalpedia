-- Prove2me | Theorems.hex_fb.hex_70.Thm_ExPostPrivacy_compensated_filter
-- name    : ExPostPrivacy.compensated_filter
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:30:04.796469+00:00
-- url     : https://prove2.me/theorems/fb704199-1427-5dc9-918b-7a57119d8bc8
-- title:
--   Predictable stopping under conditional likelihood moment bounds and exceptional mass
-- statement:
--   Fix a measurable admission rule depending on the past and current request. On every admitted round the cumulative exceptional allowance is bounded by δ. For each ordered neighboring pair, suppose there is a measurable comparison process. At each admitted history either its conditional laws are good components with a fixed charge and the quoted exceptional allowance, or the allowance is zero and the actual laws are equivalent with the following bound in each direction. For every positive r the conditional mean of exp(r L − r(r+1)c) is at most one, where L is log likelihood and c is the observed debit. In either case the cumulative debit including this round is at most ρ almost surely. Then the masked output laws are probability measures and, when δ ≤ 1, admit good components at total parameters (ρ, δ). No Brownian representation is assumed.
-- source:
--   Supporting generalization of the exponential argument of Rogers et al., https://arxiv.org/pdf/2306.13824, Section 6, Eqs. (4)–(5). The predictable gate and arbitrary conditional laws extend the source.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem compensated_filter {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (d : Rate R Y) (g : Gate R Y) (ρ δ : ℝ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ)
    (hs : ∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n w, allowed g n w →
      let h := context n w
      let M := (P.rule n h).law
      let L := (H.rule n h).law
      let e := c.val n h
      (∃ v : ℝ, Good (M x) (M x') (L x) (L x') v (d.val n h) ∧
        (∀ y, e y = v) ∧ paid c n w + v ≤ ρ) ∨
      (d.val n h = 0 ∧ ∀ U V : Measure Y,
        ((U = M x ∧ V = M x') ∨ (U = M x' ∧ V = M x)) →
        U ≪ V ∧ (∀ᵐ y ∂U, paid c n w + e y ≤ ρ) ∧
        ∀ r : ℝ, 0 < r → (∫⁻ y, (U.rnDeriv V y)^r *
          ENNReal.ofReal (Real.exp (-(r*(r+1)*e y))) ∂U) ≤ 1)) :
    let M := output P A g
    (∀ x, IsProbabilityMeasure (M x)) ∧
    (δ ≤ 1 → ∀ x x', adj x x' → Approx (M x) (M x') ρ δ) := by sorry

end ExPostPrivacy
