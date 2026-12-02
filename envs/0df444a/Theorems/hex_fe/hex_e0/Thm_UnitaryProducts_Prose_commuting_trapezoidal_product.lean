-- Prove2me | Theorems.hex_fe.hex_e0.Thm_UnitaryProducts_Prose_commuting_trapezoidal_product
-- name    : UnitaryProducts.Prose.commuting_trapezoidal_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:29:36.09016+00:00
-- url     : https://prove2.me/theorems/fee02828-3f59-5cac-9ee5-23ea1439e418
-- title:
--   Prose: commuting trapezoidal product
-- statement:
--   Half-step phases replace the left-endpoint sum by the trapezoidal sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L60-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L60-L80

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.commuting_trapezoidal_product {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t)) :
    evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) =
      evol ((1 / 2 : ℝ) • H 0 + (∑ j ∈ Finset.Ico 1 T, H (j / T)) +
        (1 / 2 : ℝ) • H 1) 1 := by sorry
