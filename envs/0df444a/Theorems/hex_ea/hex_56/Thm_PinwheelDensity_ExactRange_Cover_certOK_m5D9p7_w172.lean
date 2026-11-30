-- Prove2me | Theorems.hex_ea.hex_56.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p7_w172
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w172
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.743905+00:00
-- url     : https://prove2.me/theorems/ea5690ee-d452-5143-9317-55d4e395ec67
-- title:
--   Certificate check: words of m5D9p7, group 172
-- statement:
--   Every cyclic word stored in group 172 of the certificate data for the covering m5D9p7 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p7.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e0.hex_48.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w172

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p7_w172 :
    btOK certM5D9p7W172 = true := by sorry

end PinwheelDensity.ExactRange.Cover
