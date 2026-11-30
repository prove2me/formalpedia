-- Prove2me | Theorems.hex_db.hex_84.Thm_Nikodym_LowerBound_comap_translate_le_idealOfVars
-- name    : Nikodym.LowerBound.comap_translate_le_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:10.068243+00:00
-- url     : https://prove2.me/theorems/db8499fc-2a48-4366-bdd0-c0f405225438
-- title:
--   Lower Bound: comap translate le ideal Of Vars
-- statement:
--   Blueprint J02 (auxiliary): if `I ≤ 𝔪ₓ`, then the translated ideal `τₓ⁻¹(I)` is contained in
--   the ideal `𝔪` of the origin.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L211-L216
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L211-L216

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)

theorem Nikodym.LowerBound.comap_translate_le_idealOfVars (hx : I ≤ pointIdeal x) :
    I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) ≤
      idealOfVars (Fin d) K := by sorry
