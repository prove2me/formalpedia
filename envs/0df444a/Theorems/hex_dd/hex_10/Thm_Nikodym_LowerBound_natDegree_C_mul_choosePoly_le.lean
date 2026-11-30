-- Prove2me | Theorems.hex_dd.hex_10.Thm_Nikodym_LowerBound_natDegree_C_mul_choosePoly_le
-- name    : Nikodym.LowerBound.natDegree_C_mul_choosePoly_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:13.040832+00:00
-- url     : https://prove2.me/theorems/dd1076a0-f13d-5d91-a05b-8da9c9257d1c
-- title:
--   Lower Bound: nat Degree C mul choose Poly le
-- statement:
--   Blueprint A04′: `C Δ * choosePoly k` has degree at most `k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L88-L89
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L88-L89

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.natDegree_C_mul_choosePoly_le (Δ k : ℕ) : (C (Δ : ℚ) * choosePoly k).natDegree ≤ k := by sorry
