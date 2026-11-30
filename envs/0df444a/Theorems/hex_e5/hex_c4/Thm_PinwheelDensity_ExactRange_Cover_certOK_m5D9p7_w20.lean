-- Prove2me | Theorems.hex_e5.hex_c4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p7_w20
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w20
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:38.265662+00:00
-- url     : https://prove2.me/theorems/e5c45e49-7355-48e7-8961-8ba2031fc232
-- title:
--   Certificate check: words of m5D9p7, group 20
-- statement:
--   Every cyclic word stored in group 20 of the certificate data for the covering m5D9p7 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p7.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_43.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w20

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p7_w20 :
    btOK certM5D9p7W20 = true := by sorry

end PinwheelDensity.ExactRange.Cover
