-- Prove2me | Theorems.hex_fd.hex_9b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9pA_w17
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:29:24.746028+00:00
-- url     : https://prove2.me/theorems/fd9bfca9-67e4-56ad-a424-cc338e1d6d8f
-- title:
--   Certificate check: words of m5D9pA, group 17
-- statement:
--   Every cyclic word stored in group 17 of the certificate data for the covering m5D9pA dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9pA.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_39.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w17

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9pA_w17 :
    btOK certM5D9pAW17 = true := by sorry

end PinwheelDensity.ExactRange.Cover
