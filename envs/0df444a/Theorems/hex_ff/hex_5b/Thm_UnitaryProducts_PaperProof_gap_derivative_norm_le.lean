-- Prove2me | Theorems.hex_ff.hex_5b.Thm_UnitaryProducts_PaperProof_gap_derivative_norm_le
-- name    : UnitaryProducts.PaperProof.gap_derivative_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:43.373038+00:00
-- url     : https://prove2.me/theorems/ff5b799a-1a29-5130-9b1c-2802d36d1f6c
-- title:
--   Paper Proof: gap derivative norm le
-- statement:
--   Pointwise derivative bound used for the supremum in Example 5.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L382-L393
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L382-L393

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_derivative_norm_le (D : 𝕄) {Γ u : ℝ → ℝ} {p cp : ℝ}
    (hp : 0 ≤ p) (hcp : 0 ≤ cp)
    (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, Γ x ∈ Icc (0 : ℝ) 2)
    (hurange : MapsTo u (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(cp * Γ (u s) ^ p) • D‖ ≤ 2 ^ p * cp * ‖D‖ := by sorry
