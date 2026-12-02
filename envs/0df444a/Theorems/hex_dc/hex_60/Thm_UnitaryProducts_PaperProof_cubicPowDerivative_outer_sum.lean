-- Prove2me | Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
-- name    : UnitaryProducts.PaperProof.cubicPowDerivative_outer_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:19:56.326319+00:00
-- url     : https://prove2.me/theorems/dc6042b7-2d4e-5a96-b984-9b5ac2193eff
-- title:
--   Paper Proof: cubic Pow Derivative outer sum
-- statement:
--   The finite insertion sum in the paper's order, with all `n` insertions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L44-L54
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L44-L54

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cubicPowDerivative_outer_sum (Ω A D : 𝕄) (n : ℕ) :
    cubicPowDerivative (adL Ω) (adL A) n D =
      ∑ k ∈ Finset.range n, (adL Ω ^ k) (adL A ((adL Ω ^ (n - 1 - k)) D)) := by sorry
