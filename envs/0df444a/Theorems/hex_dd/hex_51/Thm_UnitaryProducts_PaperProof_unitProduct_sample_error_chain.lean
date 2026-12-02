-- Prove2me | Theorems.hex_dd.hex_51.Thm_UnitaryProducts_PaperProof_unitProduct_sample_error_chain
-- name    : UnitaryProducts.PaperProof.unitProduct_sample_error_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:30.718574+00:00
-- url     : https://prove2.me/theorems/dd5193a9-8990-51c3-8270-f5ceba3f5253
-- title:
--   Paper Proof: unit Product sample error chain
-- statement:
--   The two products are endpoints of their piecewise-constant evolutions
--   by equation `eq:piecewise-product`. Duhamel's bound on `[0,T]`, split into
--   its `T` unit intervals, counts precisely the sampled generators in the product.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L32-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L32-L108

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.unitProduct_sample_error_chain {H A : ℝ → 𝕄} (T : ℕ)
    (hH : IsTimeDepHamiltonian H)
    (hA : IsTimeDepHamiltonian A) :
    ‖(unitProduct A T).1 - (unitProduct H T).1‖ ≤
        (∫ t in (0 : ℝ)..T, ‖H ((⌊t⌋ : ℝ) / T) - A ((⌊t⌋ : ℝ) / T)‖) ∧
      (∫ t in (0 : ℝ)..T, ‖H ((⌊t⌋ : ℝ) / T) - A ((⌊t⌋ : ℝ) / T)‖) =
        ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖ := by sorry
