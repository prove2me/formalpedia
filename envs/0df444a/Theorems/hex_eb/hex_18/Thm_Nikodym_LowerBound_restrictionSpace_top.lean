-- Prove2me | Theorems.hex_eb.hex_18.Thm_Nikodym_LowerBound_restrictionSpace_top
-- name    : Nikodym.LowerBound.restrictionSpace_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:55.233994+00:00
-- url     : https://prove2.me/theorems/eb18d4c8-a151-5884-ac45-639705fbe82c
-- title:
--   Lower Bound: restriction Space top
-- statement:
--   Blueprint F02: the restriction space of the unit ideal is zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L92-L96
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L92-L96

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.restrictionSpace_top (t : ℕ) :
    restrictionSpace (⊤ : Ideal (MvPolynomial (Fin d) K)) t = ⊥ := by sorry
