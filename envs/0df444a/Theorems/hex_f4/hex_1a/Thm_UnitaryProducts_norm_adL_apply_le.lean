-- Prove2me | Theorems.hex_f4.hex_1a.Thm_UnitaryProducts_norm_adL_apply_le
-- name    : UnitaryProducts.norm_adL_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:04.543006+00:00
-- url     : https://prove2.me/theorems/f41aefcf-34d7-597f-b2f5-6b7e55b6a7a5
-- title:
--   Unitary Products: norm ad L apply le
-- statement:
--   **The commutator sees only the spread of `H`**: `‖H E - E H‖ ≤ 2 ‖H - c‖ ‖E‖`, because the
--   scalar `c` commutes with `E`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L73-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L73-L79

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

theorem UnitaryProducts.norm_adL_apply_le (H E : 𝕄) (c : ℂ) : ‖adL H E‖ ≤ 2 * ‖H - c • 1‖ * ‖E‖ := by sorry
