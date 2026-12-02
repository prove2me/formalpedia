-- Prove2me | Theorems.hex_dc.hex_cd.Thm_UnitaryProducts_PaperProof_norm_cubicPowDerivative_ad_le
-- name    : UnitaryProducts.PaperProof.norm_cubicPowDerivative_ad_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:47.442414+00:00
-- url     : https://prove2.me/theorems/dccd6379-0b89-588d-9a4b-f7491e0e05d8
-- title:
--   Paper Proof: norm cubic Pow Derivative ad le
-- statement:
--   Each of the `n` insertions is bounded with the spectral midpoint shift estimate
--   on the outer and inner powers and the elementary commutator estimate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L101-L116
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L101-L116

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

theorem UnitaryProducts.PaperProof.norm_cubicPowDerivative_ad_le [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (A D : 𝕄) (n : ℕ) :
    ‖cubicPowDerivative (adL Ω) (adL A) n D‖ ≤
      2 * n * w ^ (n - 1) * ‖A‖ * ‖D‖ := by sorry
