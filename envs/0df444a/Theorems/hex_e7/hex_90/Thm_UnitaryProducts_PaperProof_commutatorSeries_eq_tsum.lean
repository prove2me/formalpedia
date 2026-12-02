-- Prove2me | Theorems.hex_e7.hex_90.Thm_UnitaryProducts_PaperProof_commutatorSeries_eq_tsum
-- name    : UnitaryProducts.PaperProof.commutatorSeries_eq_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:17.709133+00:00
-- url     : https://prove2.me/theorems/e7909388-9eb9-5b8d-a63b-3dfc5bf56715
-- title:
--   Paper Proof: commutator Series eq tsum
-- statement:
--   The operator-algebra sum and the paper's matrix-valued series agree.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L289-L295
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L289-L295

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

theorem UnitaryProducts.PaperProof.commutatorSeries_eq_tsum [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (Ω D : 𝕄) (ha : ‖adL Ω‖ < 2 * π) :
    commutatorSeries c Ω D = ∑' n, (c n : ℂ) • (adL Ω ^ n) D := by sorry
