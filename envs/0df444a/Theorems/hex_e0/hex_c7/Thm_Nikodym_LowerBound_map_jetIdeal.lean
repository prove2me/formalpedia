-- Prove2me | Theorems.hex_e0.hex_c7.Thm_Nikodym_LowerBound_map_jetIdeal
-- name    : Nikodym.LowerBound.map_jetIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:31.212151+00:00
-- url     : https://prove2.me/theorems/e0c7260e-0e04-5468-a44e-c21b509ad878
-- title:
--   Lower Bound: map jet Ideal
-- statement:
--   Blueprint TR6: base change of jet ideals.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L348-L350
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L348-L350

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

theorem Nikodym.LowerBound.map_jetIdeal (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ) :
    (jetIdeal I x r).map ι = jetIdeal (I.map ι) (fun i ↦ algebraMap K K' (x i)) r := by sorry
