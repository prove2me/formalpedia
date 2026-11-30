-- Prove2me | Theorems.hex_e6.hex_8a.Thm_Nikodym_LowerBound_coeffProj_mem_of_mem_map
-- name    : Nikodym.LowerBound.coeffProj_mem_of_mem_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:31:28.912302+00:00
-- url     : https://prove2.me/theorems/e68a2512-a705-5ecc-90b8-355735c91cae
-- title:
--   Lower Bound: coeff Proj mem of mem map
-- statement:
--   Blueprint TR0: `coeffProj π` maps the extended ideal `I.map ι` back into `I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L113-L133
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L113-L133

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

theorem Nikodym.LowerBound.coeffProj_mem_of_mem_map (π : K' →ₗ[K] K) (I : Ideal (MvPolynomial (Fin d) K))
    {g' : MvPolynomial (Fin d) K'} (hg' : g' ∈ I.map ι) : coeffProj π g' ∈ I := by sorry
