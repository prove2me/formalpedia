-- Prove2me | Theorems.hex_f0.hex_5b.Thm_UnitaryProducts_Prose_sin_sq_half_le_sin_sq_half
-- name    : UnitaryProducts.Prose.sin_sq_half_le_sin_sq_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:30.750003+00:00
-- url     : https://prove2.me/theorems/f05bf67a-47a6-582a-8b6f-4b1eb527d168
-- title:
--   Prose: sin sq half le sin sq half
-- statement:
--   Proof of Lemma A.2, the warrant for the resolvent display: `sin²(φ/2) ≤ sin²(ψ/2)` for
--   `0 ≤ φ ≤ ψ ≤ π`; the paper applies it at `|φ| ≤ w/2`, where `sin²(ψ/2) = sin²(w/4)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L181-L190
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L181-L190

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

theorem UnitaryProducts.Prose.sin_sq_half_le_sin_sq_half {φ ψ : ℝ} (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ π) :
    Real.sin (φ / 2) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 := by sorry
