-- Prove2me | Theorems.hex_f3.hex_6e.Thm_UnitaryProducts_continuous_spectralBottom
-- name    : UnitaryProducts.continuous_spectralBottom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:29.720967+00:00
-- url     : https://prove2.me/theorems/f36eed86-3fd2-5be3-b5b3-339b46d3a0f3
-- title:
--   Unitary Products: continuous spectral Bottom
-- statement:
--   `spectralBottom` is continuous.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L42-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L42-L45

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.continuous_spectralBottom : Continuous (spectralBottom (d := d)) := by sorry
