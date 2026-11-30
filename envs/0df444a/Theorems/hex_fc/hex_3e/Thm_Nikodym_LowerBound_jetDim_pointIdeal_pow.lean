-- Prove2me | Theorems.hex_fc.hex_3e.Thm_Nikodym_LowerBound_jetDim_pointIdeal_pow
-- name    : Nikodym.LowerBound.jetDim_pointIdeal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:50.206406+00:00
-- url     : https://prove2.me/theorems/fc3e780d-372c-584e-ac71-3dff8de61ba5
-- title:
--   Lower Bound: jet Dim point Ideal pow
-- statement:
--   Blueprint F03: `j_{(0),x}(r) = (r + d - 1).choose d` for `r ≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L341-L345
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L341-L345

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.jetDim_pointIdeal_pow {r : ℕ} (hr : 1 ≤ r) :
    jetDim (⊥ : Ideal (MvPolynomial (Fin d) K)) x r = (r + d - 1).choose d := by sorry
