-- Prove2me | Theorems.hex_e8.hex_ac.Thm_Renaud2019_Parisian_Bridges_m4ZeroValueGridUpper
-- name    : Renaud2019.Parisian.Bridges.m4ZeroValueGridUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:31.851945+00:00
-- url     : https://prove2.me/theorems/e8ac083d-b41e-500c-9c2f-5fdd62929772
-- title:
--   Zero value grid upper
-- statement:
--   All-policy zero-start value is bounded by the supremum of finite dyadic Bellman envelopes, by funded delayed approximation and the exact finite-grid bound valid for arbitrary history.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- All-policy zero-start value is bounded by the supremum of finite
dyadic Bellman envelopes, by funded delayed approximation and the exact
finite-grid bound valid for arbitrary history. -/

theorem Renaud2019.Parisian.Bridges.m4ZeroValueGridUpper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (V : ℕ → ℕ → ℝ → ℝ≥0∞) (hV : ∀ n i, Measurable (V n i) ∧ Monotone (V n i)) :
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
    (∀ n i, i < N n → ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h n:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) (h n) ω).toReal)) *
          V n (i+1) (z-a+L.X (h n) ω) ∂P) ≤ V n i z) →
    optimalValue L p q 0 ≤ ⨆ n, V n 0 0 := by sorry
