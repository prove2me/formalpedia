-- Prove2me | Theorems.hex_f0.hex_21.Thm_Nikodym_LowerBound_eq_lineIdeal_of_le_of_quotDim_le_one
-- name    : Nikodym.LowerBound.eq_lineIdeal_of_le_of_quotDim_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:25:35.069126+00:00
-- url     : https://prove2.me/theorems/f021e877-d6e6-503f-8ab9-b8f7679ad2a1
-- title:
--   Lower Bound: eq line Ideal of le of quot Dim le one
-- statement:
--   Blueprint C08 (algebraic part): a prime ideal of quotient dimension at most one containing
--   the ideal of a line is the ideal of that line.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L148-L155
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L148-L155

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.eq_lineIdeal_of_le_of_quotDim_le_one {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hI : quotDim I ≤ 1) {b v : Fin d → K} (hv : v ≠ 0) (hle : I ≤ lineIdeal b v) :
    I = lineIdeal b v := by sorry
