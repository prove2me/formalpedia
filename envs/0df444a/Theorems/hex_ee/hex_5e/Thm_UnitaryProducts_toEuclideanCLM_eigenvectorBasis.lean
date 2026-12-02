-- Prove2me | Theorems.hex_ee.hex_5e.Thm_UnitaryProducts_toEuclideanCLM_eigenvectorBasis
-- name    : UnitaryProducts.toEuclideanCLM_eigenvectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:09.561254+00:00
-- url     : https://prove2.me/theorems/ee5eea31-1e4b-5404-a684-0fd5b8e1e50f
-- title:
--   Unitary Products: to Euclidean CLM eigenvector Basis
-- statement:
--   Eigenvectors of a Hermitian matrix, as eigenvectors of the operator `𝒯 A`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L67-L72
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L67-L72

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

theorem UnitaryProducts.toEuclideanCLM_eigenvectorBasis {A : 𝕄} (hA : A.IsHermitian) (j : Fin d) :
    𝒯 A (hA.eigenvectorBasis j) = ((hA.eigenvalues j : ℝ) : ℂ) • hA.eigenvectorBasis j := by sorry
