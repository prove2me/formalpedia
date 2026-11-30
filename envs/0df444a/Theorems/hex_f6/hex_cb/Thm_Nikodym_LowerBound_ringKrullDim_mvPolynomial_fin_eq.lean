-- Prove2me | Theorems.hex_f6.hex_cb.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin_eq
-- name    : Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:05.6742+00:00
-- url     : https://prove2.me/theorems/f6cb1bf1-25cd-5ccf-8c8f-cd68f0da21aa
-- title:
--   Lower Bound: ring Krull Dim mv Polynomial fin eq
-- statement:
--   Blueprint A01 (2): the polynomial ring in `s` variables over a field has dimension `s`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L111-L114
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L111-L114

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K]

theorem Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin_eq (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) K) = s := by sorry
