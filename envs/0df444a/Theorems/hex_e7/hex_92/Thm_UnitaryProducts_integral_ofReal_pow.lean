-- Prove2me | Theorems.hex_e7.hex_92.Thm_UnitaryProducts_integral_ofReal_pow
-- name    : UnitaryProducts.integral_ofReal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:50.443799+00:00
-- url     : https://prove2.me/theorems/e792a849-da9b-592e-8ef3-42678ad3c826
-- title:
--   Unitary Products: integral of Real pow
-- statement:
--   The scalar moments of the unit step: `∫₀¹ τ^{n+p} dτ = 1/(n+p+1)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L221-L224
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L221-L224

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.integral_ofReal_pow (m : ℕ) :
    (∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ m) = ((m : ℂ) + 1)⁻¹ := by sorry
