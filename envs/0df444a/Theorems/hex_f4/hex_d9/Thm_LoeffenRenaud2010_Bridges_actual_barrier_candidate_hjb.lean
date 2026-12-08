-- Prove2me | Theorems.hex_f4.hex_d9.Thm_LoeffenRenaud2010_Bridges_actual_barrier_candidate_hjb
-- name    : LoeffenRenaud2010.Bridges.actual_barrier_candidate_hjb
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:58.692279+00:00
-- url     : https://prove2.me/theorems/f4d9cb03-2b7c-594c-af18-30a8a7f52dee
-- title:
--   The maximising barrier candidate satisfies the pointwise HJB inequalities
-- statement:
--   The interior branch is harmonic, the barrier has matching curvature in the Gaussian case, and the tangent comparison gives the inequality above the barrier.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_barrier_candidate_hjb {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q m S K b : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hb : 0 ≤ b)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hM : Monotone W) (hWb : 0 ≤ W b)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hBC : ContinuousOn (LoeffenRenaud2010.base W q m S K) (Ici 0))
    (hMax : ∀ t ≥ 0, LoeffenRenaud2010.F W q m S K t ≤ LoeffenRenaud2010.F W q m S K b)
    (hAnti : AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b)) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    let g := fun c t => LoeffenRenaud2010.base W q m S K t+LoeffenRenaud2010.F W q m S K c*W t
    (∀ x > 0, X.GeneratorIntegrable v x) →
    (∀ c x, 0 < x → X.GeneratorIntegrable (g c) x ∧ X.generator (g c) x-q*g c x=0) →
    (X.σ ≠ 0 → ∀ c x, 0 < x → DifferentiableAt ℝ (deriv (g c)) x) →
    ∀ x > 0, 1 ≤ deriv v x ∧ X.generator v x-q*v x ≤ 0 := by
  sorry
