-- Prove2me | Theorems.hex_ef.hex_fb.Thm_LoeffenRenaud2010_Bridges_actual_expected_frozen_grid_budget
-- name    : LoeffenRenaud2010.Bridges.actual_expected_frozen_grid_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:05.447469+00:00
-- url     : https://prove2.me/theorems/effbbb7e-e19f-5341-9be1-5bcf63c5561d
-- title:
--   The original dividend grid has a stopped expected cash bound with a frozen terminal cell
-- statement:
--   On active cells use exact exponential conditional expectations. Charge cash only on cells completed before the stopping clock.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal BigOperators _root_.Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem LoeffenRenaud2010.Bridges.actual_expected_frozen_grid_budget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (x q α B e : ℝ) (hq : 0 ≤ q) (hα : 0 ≤ α)
    (he : 0 ≤ e) (hxB : x ≤ B)
    (J : ℕ) (c : ℕ → ℝ)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (N : ℕ) (m : Ω → ℕ) (hm : ∀ ω, m ω ≤ N)
    (hStop : ∀ i < N, MeasurableSet[𝓕 (u i)] {ω | i < m ω})
    (hA0 : ∀ ω, 0 ≤ x-rightLimit D 0 ω)
    (hPost : ∀ ω i, i < m ω → 0 ≤ x+X.X (u i) ω-rightLimit D (u i) ω)
    (hPre : ∀ ω i, i+1 < m ω →
      x+X.X (u (i+1)) ω-rightLimit D (u i) ω ≤ B)
    (hActive : ∀ ω i, i < m ω → x+X.X (u i) ω-rightLimit D (u i) ω ≤ B)
    (hMono : ∀ ω, Monotone (fun i => rightLimit D (u i) ω)) :
    let f := fun z => ∑ j ∈ Finset.range J, c j*Real.exp ((j:ℝ)*z)
    let V := fun i ω => Real.exp (-q*(u i:ℝ)) * f (x+X.X (u i) ω-rightLimit D (u i) ω)
    let W := fun i ω => Real.exp (-q*(u (i+1):ℝ)) * f (x+X.X (u (i+1)) ω-rightLimit D (u i) ω)
    let Cash := fun ω => α*rightLimit D 0 ω+
      ∑ i ∈ Finset.range (m ω-1), α*(Real.exp (-q*(u (i+1):ℝ)) *
        (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω))
    let Term := fun ω => if m ω = 0 then V 0 ω else W (m ω-1) ω
    (ContDiff ℝ 1 f) →
    (∀ z ∈ Icc 0 B, α ≤ deriv f z) →
    (∀ i < N, ∀ z ∈ Icc 0 B, (∑ j ∈ Finset.range J,
      c j * Real.exp ((j:ℝ)*z) *
        (Real.exp (((u (i+1)-u i : ℝ≥0):ℝ)*(X.ψ (j:ℝ)-q))-1)) ≤
          e * ((u (i+1)-u i : ℝ≥0):ℝ)) →
    Integrable Cash P → Integrable Term P →
    (∫ ω, Cash ω ∂P)+(∫ ω, Term ω ∂P) ≤
      f x+∑ i ∈ Finset.range N, e*((u (i+1)-u i : ℝ≥0):ℝ) := by
  sorry
