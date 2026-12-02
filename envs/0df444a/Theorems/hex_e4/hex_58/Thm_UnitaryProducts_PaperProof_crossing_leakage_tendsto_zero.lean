-- Prove2me | Theorems.hex_e4.hex_58.Thm_UnitaryProducts_PaperProof_crossing_leakage_tendsto_zero
-- name    : UnitaryProducts.PaperProof.crossing_leakage_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:39.078153+00:00
-- url     : https://prove2.me/theorems/e4581da0-748e-57dc-8390-21cc834ce21d
-- title:
--   Paper Proof: crossing leakage tendsto zero
-- statement:
--   The final implication in Section 5: a continuous leakage tending to zero
--   transfers through an operator comparison tending to zero. The cited
--   Avron--Elgart theorem supplies the continuous limit, not a new project axiom.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L82-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L82-L88

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.crossing_leakage_tendsto_zero {a b e : ℕ → ℝ}
    (ha : ∀ T, 0 ≤ a T) (hbound : ∀ᶠ T in atTop, a T ≤ b T + e T)
    (hb : Tendsto b atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by sorry
