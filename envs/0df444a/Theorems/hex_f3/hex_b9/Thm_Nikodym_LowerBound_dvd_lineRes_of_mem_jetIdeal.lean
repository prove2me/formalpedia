-- Prove2me | Theorems.hex_f3.hex_b9.Thm_Nikodym_LowerBound_dvd_lineRes_of_mem_jetIdeal
-- name    : Nikodym.LowerBound.dvd_lineRes_of_mem_jetIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:23.218622+00:00
-- url     : https://prove2.me/theorems/f3b9c0c4-5a87-581e-b729-adcb4bb74cc5
-- title:
--   Lower Bound: dvd line Res of mem jet Ideal
-- statement:
--   Blueprint L01: if `I ≤ λ_{b,v}` and `g ∈ I ⊔ 𝔪_{b+av} ^ r`, then `(T - a)^r` divides
--   `res_{b,v} g`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L56-L75
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L56-L75

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.dvd_lineRes_of_mem_jetIdeal (b v : Fin d → K) (a : K)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I ≤ lineIdeal b v)
    {g : MvPolynomial (Fin d) K} (r : ℕ) (hg : g ∈ jetIdeal I (b + a • v) r) :
    (Polynomial.X - Polynomial.C a) ^ r ∣ lineRes b v g := by sorry
