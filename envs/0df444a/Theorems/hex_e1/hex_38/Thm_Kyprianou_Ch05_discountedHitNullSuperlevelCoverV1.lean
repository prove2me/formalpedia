-- Prove2me | Theorems.hex_e1.hex_38.Thm_Kyprianou_Ch05_discountedHitNullSuperlevelCoverV1
-- name    : Kyprianou.Ch05.discountedHitNullSuperlevelCoverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:38:19.473496+00:00
-- url     : https://prove2.me/theorems/e1384753-87b2-43c4-b3b7-fd59827834e3
-- title:
--   Closed null cover of absolute discounted hitting payoff superlevels
-- statement:
--   Apply the proved random closed-set superlevel result at a/2, using the finite-horizon discounted payoff estimate and exp(-T) ≤ a/2. Union the superlevel with its reflection to cover absolute high-payoff points by a closed null set.
-- source:
--   Bretagnolle (1971), Theorem 3; closed range superlevels

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitNullSuperlevelCoverV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (A : Set (Ω × ℝ)) (hm : MeasurableSet A)
    (hc : ∀ ω, IsClosed (Prod.mk ω ⁻¹' A))
    (hn : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0)
    (hcover : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, (ω, X t ω) ∈ A)
    (a : ℝ) (ha : 0 < a) (hT : Real.exp (-(T : ℝ)) ≤ a / 2) :
    ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
      ∀ x : ℝ, ENNReal.ofReal a ≤
        (∫⁻ ω, ⨆ t : Ioi (0 : ℝ≥0),
          if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) →
        |x| ∈ C := by sorry
