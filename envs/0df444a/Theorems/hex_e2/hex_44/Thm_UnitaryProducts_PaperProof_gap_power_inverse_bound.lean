-- Prove2me | Theorems.hex_e2.hex_44.Thm_UnitaryProducts_PaperProof_gap_power_inverse_bound
-- name    : UnitaryProducts.PaperProof.gap_power_inverse_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:03.87735+00:00
-- url     : https://prove2.me/theorems/e244b2fd-7636-5913-826b-3d1b53f03f14
-- title:
--   Paper Proof: gap power inverse bound
-- statement:
--   For every `p ≤ 3/2`, the gap power in Example 5.1 is bounded by an
--   inverse gap, uniformly for `0 < g ≤ 2`, including the endpoint `p = 3/2`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L812-L822
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L812-L822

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

theorem UnitaryProducts.PaperProof.gap_power_inverse_bound {p g : ℝ} (hp : p ≤ 3 / 2)
    (hg : 0 < g) (hg2 : g ≤ 2) :
    g ^ (2 - 2 * p) ≤ 2 ^ (3 - 2 * p) / g := by sorry
