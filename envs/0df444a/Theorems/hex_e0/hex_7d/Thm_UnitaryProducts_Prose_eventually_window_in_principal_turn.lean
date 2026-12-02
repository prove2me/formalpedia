-- Prove2me | Theorems.hex_e0.hex_7d.Thm_UnitaryProducts_Prose_eventually_window_in_principal_turn
-- name    : UnitaryProducts.Prose.eventually_window_in_principal_turn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:29.898193+00:00
-- url     : https://prove2.me/theorems/e07d95c6-ec7b-5c1f-afa4-8e537d80fecf
-- title:
--   Prose: eventually window in principal turn
-- statement:
--   Section 4, the logarithm lemma: a neighborhood with half the omitted-arc length as margin.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L57-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L57-L70

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.eventually_window_in_principal_turn {a : ℝ → ℝ} {s₀ θ : ℝ} {S : Set ℝ}
    (ha : ContinuousWithinAt a S s₀) (hθ : 0 < θ) :
    ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < θ / 2 ∧
      ∀ x ∈ Icc (a s) (a s + (2 * π - θ)),
        x - (a s₀ + (2 * π - θ) / 2) ∈ Ioo (-π) π := by sorry
