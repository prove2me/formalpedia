-- Prove2me | Theorems.hex_f8.hex_c0.Thm_UnitaryProducts_PaperProof_phase_distance
-- name    : UnitaryProducts.PaperProof.phase_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:26:40.276898+00:00
-- url     : https://prove2.me/theorems/f8c0adb8-9d83-5268-b5e5-2ad6323915d2
-- title:
--   Paper Proof: phase distance
-- statement:
--   Multiplication by a scalar phase preserves distances. This is the endpoint
--   norm step in equation `eq:centre`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L263-L265
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L263-L265

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.phase_distance (θ : ℝ) (X Y : 𝕄) :
    ‖Complex.exp ((θ : ℂ) * I) • X - Complex.exp ((θ : ℂ) * I) • Y‖ = ‖X - Y‖ := by sorry
