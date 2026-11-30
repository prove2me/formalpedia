-- Prove2me | Theorems.hex_fd.hex_8f.Thm_Nikodym_LowerBound_quotDim_map
-- name    : Nikodym.LowerBound.quotDim_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:10:34.994238+00:00
-- url     : https://prove2.me/theorems/fd8fce91-b4d4-5aa3-ad4d-ab021e2eaf6f
-- title:
--   Lower Bound: quot Dim map
-- statement:
--   Blueprint TR3: **base change preserves the quotient dimension.** For every ideal `I` of
--   `P = MvPolynomial (Fin d) K` and every field extension `K ⊆ K'`,
--   `quotDim (I.map ι) = quotDim I` where `ι = MvPolynomial.map (algebraMap K K')`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChangePrime.lean#L161-L260
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChangePrime.lean#L161-L260

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
open BaseChangePrime

theorem Nikodym.LowerBound.quotDim_map (I : Ideal (MvPolynomial (Fin d) K)) :
    quotDim (I.map (MvPolynomial.map (algebraMap K K'))) = quotDim I := by sorry
