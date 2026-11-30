-- Prove2me | Theorems.hex_fd.hex_e1.Thm_Nikodym_LowerBound_eval_C_mul_choosePoly_natCast
-- name    : Nikodym.LowerBound.eval_C_mul_choosePoly_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:10.641945+00:00
-- url     : https://prove2.me/theorems/fde12243-3e83-53f4-908d-32e5fac54c78
-- title:
--   Lower Bound: eval C mul choose Poly nat Cast
-- statement:
--   Blueprint A04′: `(C Δ * choosePoly k).eval t = Δ * (t + k).choose k` for `t : ℕ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L83-L85
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L83-L85

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.eval_C_mul_choosePoly_natCast (Δ k t : ℕ) :
    (C (Δ : ℚ) * choosePoly k).eval (t : ℚ) = ((Δ * (t + k).choose k : ℕ) : ℚ) := by sorry
