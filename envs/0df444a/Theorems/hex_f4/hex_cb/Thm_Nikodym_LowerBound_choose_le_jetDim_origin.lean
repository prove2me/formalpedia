-- Prove2me | Theorems.hex_f4.hex_cb.Thm_Nikodym_LowerBound_choose_le_jetDim_origin
-- name    : Nikodym.LowerBound.choose_le_jetDim_origin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:03.257148+00:00
-- url     : https://prove2.me/theorems/f4cbba36-73db-556e-adc0-8acba54831a8
-- title:
--   Lower Bound: choose le jet Dim origin
-- statement:
--   Blueprint J02: **the local jet minimum at the origin.** For `K` infinite, `I` a prime ideal
--   of `P = MvPolynomial (Fin d) K` contained in the ideal `𝔪` of the origin, and `r ≥ 1`,
--   `(r + k - 1).choose k ≤ jetDim I 0 r` where `k = quotDim I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L173-L184
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L173-L184

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.choose_le_jetDim_origin [Infinite K] (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hI : I ≤ idealOfVars (Fin d) K) {r : ℕ} (hr : 1 ≤ r) :
    (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I 0 r := by sorry
