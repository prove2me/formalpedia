-- Prove2me | Theorems.hex_dc.hex_b8.Thm_Nikodym_LowerBound_quotDim_anti
-- name    : Nikodym.LowerBound.quotDim_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:58:39.46618+00:00
-- url     : https://prove2.me/theorems/dcb85c0c-7d58-5784-8373-5eb3e016e7d4
-- title:
--   Lower Bound: quot Dim anti
-- statement:
--   Blueprint C08: `quotDim` is antitone: `I ≤ J ≠ P_d` gives `quotDim J ≤ quotDim I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L123-L129
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L123-L129

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.quotDim_anti {I J : Ideal (MvPolynomial (Fin d) K)} (hIJ : I ≤ J) (hJ : J ≠ ⊤) :
    quotDim J ≤ quotDim I := by sorry
