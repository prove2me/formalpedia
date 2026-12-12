-- Prove2me | Theorems.hex_e1.hex_b8.Thm_Helfgott_g2_tail_ok_book
-- name    : Helfgott.g2_tail_ok_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T00:43:30.840222+00:00
-- url     : https://prove2.me/theorems/e1b859d2-8d73-51b7-8b69-ad9c2134b6df
-- statement:
--   [H, (5.31)] kernel check: the G2 tail walk over k < 11815 gives Phi = 814940993196246650988643 and outer sum = 39974717715721261117728802693483729514802697639698853009160571

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_ok_book :
    (sV.Phi = 814940993196246650988643 ∧
      outerC sV.tv sV.dl.reverse 5000 =
        39974717715721261117728802693483729514802697639698853009160571) := by
  sorry

end Helfgott
