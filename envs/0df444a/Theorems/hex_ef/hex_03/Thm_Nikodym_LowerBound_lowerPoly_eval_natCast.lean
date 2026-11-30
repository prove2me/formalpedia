-- Prove2me | Theorems.hex_ef.hex_03.Thm_Nikodym_LowerBound_lowerPoly_eval_natCast
-- name    : Nikodym.LowerBound.lowerPoly_eval_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:44.25621+00:00
-- url     : https://prove2.me/theorems/ef0382c2-9cf5-5feb-b02d-57454640a551
-- title:
--   Lower Bound: lower Poly eval nat Cast
-- statement:
--   Blueprint A04′: `(lowerPoly k e).eval t = ∑ i, (t - e i + k).choose k` for `t ≥ e i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L53-L57
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L53-L57

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.lowerPoly_eval_natCast (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) {t : ℕ} (ht : ∀ i, e i ≤ t) :
    (lowerPoly k e).eval (t : ℚ) = ((∑ i, (t - e i + k).choose k : ℕ) : ℚ) := by sorry
