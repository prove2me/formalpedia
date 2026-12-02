-- Prove2me | Theorems.hex_ed.hex_75.Thm_UnitaryProducts_PaperProof_duhamel_display_chain
-- name    : UnitaryProducts.PaperProof.duhamel_display_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:25.879332+00:00
-- url     : https://prove2.me/theorems/ed7581ef-6896-55ea-998f-457372b288fd
-- title:
--   Paper Proof: duhamel display chain
-- statement:
--   Equation (2.3), `eq:duhamel`: unitarity and the integral norm inequality after
--   the zero-correction specialization of Theorem 2.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Steps2.lean#L32-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Steps2.lean#L32-L50

module
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.duhamel_display_chain {K G U V : ℝ → 𝕄} {a b : ℝ} (hab : a ≤ b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hidentity : star (U b) * V b - 1 =
      ∫ t in a..b, I • (star (U t) * (K t - G t) * V t)) :
    ‖V b - U b‖ = ‖star (U b) * V b - 1‖ ∧
    ‖star (U b) * V b - 1‖ =
      ‖∫ t in a..b, I • (star (U t) * (K t - G t) * V t)‖ ∧
    ‖∫ t in a..b, I • (star (U t) * (K t - G t) * V t)‖ ≤
      ∫ t in a..b, ‖K t - G t‖ := by sorry
