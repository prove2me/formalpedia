-- Prove2me | Theorems.hex_ff.hex_55.Thm_UnitaryProducts_inner_shift
-- name    : UnitaryProducts.inner_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:48.481299+00:00
-- url     : https://prove2.me/theorems/ff551b01-1443-5892-b03a-2f75a1fed864
-- title:
--   Unitary Products: inner shift
-- statement:
--   Coordinates of `(T - m) v` for `T` diagonal in `b`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L171-L176
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L171-L176

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
variable {T : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
open Classical

theorem UnitaryProducts.inner_shift {m : ℝ} (hT : IsDiag b ev T) (j : Fin d) (v : (EuclideanSpace ℂ (Fin d))) :
    ⟪b j, (T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) v⟫_ℂ = ((ev j - m :
      ℝ) : ℂ) * ⟪b j, v⟫_ℂ := by sorry
