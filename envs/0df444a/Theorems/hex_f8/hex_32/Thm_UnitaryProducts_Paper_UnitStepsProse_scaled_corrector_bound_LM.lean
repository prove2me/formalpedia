-- Prove2me | Theorems.hex_f8.hex_32.Thm_UnitaryProducts_Paper_UnitStepsProse_scaled_corrector_bound_LM
-- name    : UnitaryProducts.Paper.UnitStepsProse.scaled_corrector_bound_LM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:21.897514+00:00
-- url     : https://prove2.me/theorems/f8328733-8d3d-5ebb-90e8-63a9cc88d71b
-- title:
--   Unit Steps Prose: scaled corrector bound LM
-- statement:
--   Multiplying the corrector bound by NL gives the scaled bound in the proof of Lemma A.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualPointwise.lean#L28-L38
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualPointwise.lean#L28-L38

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Set MeasureTheory Complex Real Filter
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.Paper.UnitStepsProse.scaled_corrector_bound_LM {E : Type*} [SeminormedAddCommGroup E]
    {Y : E} {T L c₀ τ : ℝ} {N : ℕ} (hL : 0 ≤ L)
    (hy : ‖Y‖ ≤ (c₀ + τ ^ 2 / 2) * (T / (N : ℝ) ^ 2) * L) :
    N * L * ‖Y‖ ≤ N * L * (c₀ + τ ^ 2 / 2) * (T / (N : ℝ) ^ 2) * L ∧
      N * L * (c₀ + τ ^ 2 / 2) * (T / (N : ℝ) ^ 2) * L =
        (c₀ + τ ^ 2 / 2) * (T / N) * L ^ 2 := by sorry
