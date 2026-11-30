-- Prove2me | Theorems.hex_ee.hex_86.Thm_Nikodym_LowerBound_mem_restrictionSpace_iff
-- name    : Nikodym.LowerBound.mem_restrictionSpace_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:49.347901+00:00
-- url     : https://prove2.me/theorems/ee863d10-267a-593a-8d30-a7d2df775aa9
-- title:
--   Lower Bound: mem restriction Space iff
-- statement:
--   Blueprint F02: membership in `V_I(t)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L56-L59
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L56-L59

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.mem_restrictionSpace_iff {v : MvPolynomial (Fin d) K ⧸ I} :
    v ∈ restrictionSpace I t ↔
      ∃ f ∈ restrictTotalDegree (Fin d) K t, Ideal.Quotient.mk I f = v := by sorry
