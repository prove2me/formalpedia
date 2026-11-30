-- Prove2me | Theorems.hex_f1.hex_08.Thm_Nikodym_LowerBound_comap_map_eq_self
-- name    : Nikodym.LowerBound.comap_map_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:37:45.165192+00:00
-- url     : https://prove2.me/theorems/f10809ca-fe09-5d66-b89e-8a0ed778f715
-- title:
--   Lower Bound: comap map eq self
-- statement:
--   Blueprint TR1: `(I.map ι).comap ι = I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L183-L188
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L183-L188

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.comap_map_eq_self (I : Ideal (MvPolynomial (Fin d) K)) : (I.map ι).comap ι = I := by sorry
