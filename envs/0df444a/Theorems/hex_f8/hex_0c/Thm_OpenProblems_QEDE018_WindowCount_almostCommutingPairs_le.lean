-- Prove2me | Theorems.hex_f8.hex_0c.Thm_OpenProblems_QEDE018_WindowCount_almostCommutingPairs_le
-- name    : OpenProblems.QEDE018.WindowCount.almostCommutingPairs_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:29:57.889188+00:00
-- url     : https://prove2.me/theorems/f80c887a-b697-5609-a2db-86d8ba98884d
-- title:
--   Counting almost commuting permutation pairs
-- statement:
--   For permutations $r,u$ of $[m]$ let $\operatorname{dis}(r,u)=\#\{s: u(r(s))\ne r(u(s))\}$ and $P_m=(m+1)^{2\lfloor\sqrt m\rfloor}$. For all $m\ge1$ and $t\ge0$,
--   $$\#\{(r,u)\in S_m^2:\operatorname{dis}(r,u)\le t\}\le m!\,P_m\,(1+m)^t.$$
--
--   For $t=0$ this says the number of commuting pairs is at most $m!$ times a subexponential factor (in fact it equals $m!\,p(m)$); each disagreement costs at most a polynomial factor.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem almostCommutingPairs_le (m t : ℕ) (hm : 1 ≤ m) :
    Nat.card {p : Perm m × Perm m // disagreements p.1 p.2 ≤ t} ≤
      m.factorial * profileBound m * (1 + m) ^ t := by sorry
end OpenProblems.QEDE018.WindowCount
