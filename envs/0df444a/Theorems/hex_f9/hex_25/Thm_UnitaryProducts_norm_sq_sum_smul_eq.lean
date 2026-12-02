-- Prove2me | Theorems.hex_f9.hex_25.Thm_UnitaryProducts_norm_sq_sum_smul_eq
-- name    : UnitaryProducts.norm_sq_sum_smul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:05.94288+00:00
-- url     : https://prove2.me/theorems/f925a5c6-44d9-58f8-a5b6-86239e4a688d
-- title:
--   Unitary Products: norm sq sum smul eq
-- statement:
--   `‖∑ cᵢ wᵢ‖² = ∑ |cᵢ|²` for an orthonormal family.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L44-L48
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L44-L48

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
variable {ι : Type*} [Fintype ι]

theorem UnitaryProducts.norm_sq_sum_smul_eq {w : ι → 𝔼} (hw : Orthonormal ℂ w) (c : ι → ℂ) :
    ‖∑ i, c i • w i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by sorry
