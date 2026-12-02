-- Prove2me | Theorems.hex_eb.hex_5e.Thm_UnitaryProducts_continuousOn_energy_rescale
-- name    : UnitaryProducts.continuousOn_energy_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:58.330146+00:00
-- url     : https://prove2.me/theorems/eb5e0e30-ee54-548a-abb8-3d960cb3d2f0
-- title:
--   Unitary Products: continuous On energy rescale
-- statement:
--   Continuity is preserved on the rescaled interval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/EnergyRescale.lean#L43-L47
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/EnergyRescale.lean#L43-L47

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.continuousOn_energy_rescale {U : ℝ → 𝕄} {T c : ℝ} (hc : 0 < c)
    (hU : ContinuousOn U (Icc 0 T)) :
    ContinuousOn (fun t ↦ U (c * t)) (Icc 0 (T / c)) := by sorry
