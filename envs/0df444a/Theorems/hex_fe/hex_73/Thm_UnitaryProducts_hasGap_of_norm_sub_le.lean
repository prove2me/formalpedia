-- Prove2me | Theorems.hex_fe.hex_73.Thm_UnitaryProducts_hasGap_of_norm_sub_le
-- name    : UnitaryProducts.hasGap_of_norm_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:03.313215+00:00
-- url     : https://prove2.me/theorems/fe73da4e-4f27-5a9a-a7d5-ee7331076bdd
-- title:
--   Unitary Products: has Gap of norm sub le
-- statement:
--   **A gap survives a perturbation.**  If `A` has no eigenvalues in the collar
--   `c < |λ − m| < c + δ` and `‖A − B‖ ≤ η`, then `B` has none in `c + η < |λ − m| < c + δ − η`:
--   a gap `δ − 2η` around the window widened by `η`. The separation step of the unnumbered endpoint
--   projector estimate uses
--   it (`endpoint_complement_separation`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L154-L162
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L154-L162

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

theorem UnitaryProducts.hasGap_of_norm_sub_le {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {m c δ η : ℝ} (hgap : HasGap hA m c δ) (hη : ‖A - B‖ ≤ η) :
    HasGap hB m (c + η) (δ - 2 * η) := by sorry
