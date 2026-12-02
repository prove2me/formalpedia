-- Prove2me | Theorems.hex_de.hex_71.Thm_UnitaryProducts_PaperProof_gap_power_inverse_isBigO
-- name    : UnitaryProducts.PaperProof.gap_power_inverse_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:04.191857+00:00
-- url     : https://prove2.me/theorems/de7192ef-1a0f-5ecb-8f08-10c4e1cea808
-- title:
--   Paper Proof: gap power inverse is Big O
-- statement:
--   The inverse-gap order asserted after Example 5.1, including `p=3/2`.
--   Composing this with `gap_energy_isBigO` gives the claimed order of `𝓔₂(H)`;
--   the integer factor count then uses `gap_truncated_factor_count`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L827-L835
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L827-L835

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

theorem UnitaryProducts.PaperProof.gap_power_inverse_isBigO {ι : Type*} (l : Filter ι) {p : ℝ}
    (hp : p ≤ 3 / 2) (g : ι → ℝ) (hg : ∀ i, 0 < g i ∧ g i ≤ 2) :
    (fun i ↦ g i ^ (2 - 2 * p)) =O[l] (fun i ↦ 1 / g i) := by sorry
