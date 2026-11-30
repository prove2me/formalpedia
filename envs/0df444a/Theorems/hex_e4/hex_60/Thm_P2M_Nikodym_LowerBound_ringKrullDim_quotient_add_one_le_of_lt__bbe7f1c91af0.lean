-- Prove2me | Theorems.hex_e4.hex_60.Thm_P2M_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt__bbe7f1c91af0
-- name    : P2M_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt__bbe7f1c91af0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:21:35.977377+00:00
-- url     : https://prove2.me/theorems/e4607b57-b3ec-5bc5-bf78-b5e297b5fc40
-- title:
--   P2 M Nikodym Lower Bound ring Krull Dim quotient add one le of lt  bbe7f1c91af0: P2 M Nikodym Lower Bound ring Krull Dim quotient add one le of lt  bbe7f1c91af0
-- statement:
--   Blueprint A01 (6): a strictly larger prime has strictly smaller quotient dimension.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L365-L367
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L365-L367

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]

theorem P2M_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt__bbe7f1c91af0 {J : Ideal (MvPolynomial (Fin d) K)} (h : I < J) :
    ringKrullDim (MvPolynomial (Fin d) K ⧸ J) + 1 ≤ ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by sorry

alias «Nikodym».«LowerBound».«ringKrullDim_quotient_add_one_le_of_lt'» := P2M_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt__bbe7f1c91af0
