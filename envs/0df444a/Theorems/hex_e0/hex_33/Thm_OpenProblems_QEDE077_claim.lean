-- Prove2me | Theorems.hex_e0.hex_33.Thm_OpenProblems_QEDE077_claim
-- name    : OpenProblems.QEDE077.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:26.090052+00:00
-- url     : https://prove2.me/theorems/e033871b-97a6-5ade-93d7-2266178ea4af
-- title:
--   Critical linear firefighter rate on Z^3
-- statement:
--   Let c* = inf{c : for every finite initial fire B_0 ⊂ Z^3 there is a protection schedule with at most ⌊ct⌋ newly protected vertices at step t that keeps the total burnt set finite}. Elementary: the growth recursion |B_{t+1}| ≥ |B_t| + |∂B_t| − c(t+1)(t+2)/2 with the Wang–Wang vertex-isoperimetric inequality in Z^3 gives c* ≥ 32/27; numerics suggest a static wall gives c* ≲ 6.4. Target: prove c* > 32/27, i.e. some rate c > 32/27 fails to contain some finite outbreak.
-- source:
--   QED open problem QED-E077, https://floration.github.io/QED/#QED-E077

import Mathlib
import Definitions.hex_98.hex_44.Def_QED_E077

namespace OpenProblems.QEDE077
theorem claim : Claim := by sorry
end OpenProblems.QEDE077
