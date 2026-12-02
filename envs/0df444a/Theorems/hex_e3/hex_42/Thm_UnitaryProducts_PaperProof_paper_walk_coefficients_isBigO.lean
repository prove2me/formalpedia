-- Prove2me | Theorems.hex_e3.hex_42.Thm_UnitaryProducts_PaperProof_paper_walk_coefficients_isBigO
-- name    : UnitaryProducts.PaperProof.paper_walk_coefficients_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:52.623582+00:00
-- url     : https://prove2.me/theorems/e34204e5-26e4-5144-8135-2be1faa5eb36
-- title:
--   Paper Proof: paper walk coefficients is Big O
-- statement:
--   Appendix B and Theorem 4.6: each of the three coefficients of
--   `𝓔̃_w(W)` is bounded by a constant times the inverse cube of the free arc.
--   The first two exact equivalents are inverse squares, hence give the weaker
--   common bound after multiplying their scaled limits by the free arc.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L263-L308
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L263-L308

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.paper_walk_coefficients_isBigO :
    let κ : ℝ → ℝ := fun w ↦ if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun θ ↦ cellConstant (2 * π - θ) * κ (2 * π - θ))
      (fun θ : ℝ ↦ 1 / θ ^ 3) ∧
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun θ ↦ (1 / 24 + frameMult (2 * π - θ)) * κ (2 * π - θ))
      (fun θ : ℝ ↦ 1 / θ ^ 3) ∧
    Asymptotics.IsBigO (𝓝[>] 0) (fun θ ↦ paperWalkSquare (2 * π - θ))
      (fun θ : ℝ ↦ 1 / θ ^ 3) := by sorry
