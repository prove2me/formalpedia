-- Prove2me | Theorems.hex_ff.hex_73.Thm_UnitaryProducts_PaperProof_cell_conjugated_hasDerivAt
-- name    : UnitaryProducts.PaperProof.cell_conjugated_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:30:06.390156+00:00
-- url     : https://prove2.me/theorems/ff73db8b-7432-5649-8d22-781d5cd7d4fd
-- title:
--   Paper Proof: cell conjugated has Deriv At
-- statement:
--   Lemma A.1: multiplying the cell equation by the two integrating factors
--   cancels its commutator. This applies to any solution, not just the constructed one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L212-L231
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L212-L231

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cell_conjugated_hasDerivAt (Ω D : 𝕄) {Y : ℝ → 𝕄} {τ : ℝ}
    (hY : HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) :
    HasDerivAt (fun t ↦ evol Ω (-t) * Y t * evol Ω t)
      (τ • (evol Ω (-τ) * D * evol Ω τ)) τ := by sorry
