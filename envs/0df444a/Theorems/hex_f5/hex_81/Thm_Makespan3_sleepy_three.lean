-- Prove2me | Theorems.hex_f5.hex_81.Thm_Makespan3_sleepy_three
-- name    : Makespan3.sleepy_three
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:10:04.505745+00:00
-- url     : https://prove2.me/theorems/f5815a14-304f-5f1f-ab9a-1d7f38c4efbd
-- title:
--   SLEEPY three-job lower bound
-- statement:
--   For $0\le\alpha\le1$, static SLEEPY with fraction $\alpha$ has forced ratio at least $1+2\alpha$. Three unit jobs arrive at $0$, and the last one cannot start before $2\alpha$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_three (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ForcedLower (sleepy α) (1 + 2*α) := by sorry

end Makespan3
