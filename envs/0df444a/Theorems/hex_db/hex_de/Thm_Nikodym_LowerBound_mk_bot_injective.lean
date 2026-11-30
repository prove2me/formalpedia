-- Prove2me | Theorems.hex_db.hex_de.Thm_Nikodym_LowerBound_mk_bot_injective
-- name    : Nikodym.LowerBound.mk_bot_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:55:13.960606+00:00
-- url     : https://prove2.me/theorems/dbde0cf3-1d42-53ef-a228-cc0d00579e9d
-- title:
--   Lower Bound: mk bot injective
-- statement:
--   Blueprint F02: the quotient map by the zero ideal is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L109-L113
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L109-L113

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.mk_bot_injective :
    Function.Injective (Ideal.Quotient.mkₐ K (⊥ : Ideal (MvPolynomial (Fin d) K))).toLinearMap := by sorry
