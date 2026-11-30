-- Prove2me | Theorems.hex_e4.hex_84.Thm_mul_card_le_of_strictMonoOn
-- name    : mul_card_le_of_strictMonoOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:36.392012+00:00
-- url     : https://prove2.me/theorems/e484e1f6-3590-55a3-ab6b-e153e2643d82
-- title:
--   mul card le of strict Mono On: mul card le of strict Mono On
-- statement:
--   A strictly increasing branch starting at `0` which meets the level `α` (mod `2π`) at `N`
--   times in `(0, b)` reaches at least `α N` at time `b`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5225-L5287
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5225-L5287

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem mul_card_le_of_strictMonoOn {f : ℝ → ℝ} {b α : ℝ} (hb : 0 ≤ b)
    (hf : StrictMonoOn f (Icc 0 b)) (hf0 : f 0 = 0) (hα0 : 0 < α) (hα : α < 2 * Real.pi)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Ioo 0 b ∧ exp (f t * I) = exp (α * I)) :
    α * s.card ≤ f b := by sorry
