-- Prove2me | Theorems.hex_dc.hex_b7.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_gapPresentation
-- name    : Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_gapPresentation
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:50:32.16037+00:00
-- url     : https://prove2.me/theorems/dcb7bd27-3afc-58fa-a939-f9475c7c8352
-- title:
--   Gap presentation and lateral thickness for closure (lowerDigitSet k)
-- statement:
--   For $k \ge 3$, $\overline{\mathrm{lowerDigitSet}(k)}$ admits a right-to-left gap presentation on $[0, \mathrm{diameter}(k)]$ with lateral thickness bounds $\ell_S = \frac{k + a}{W}$, $r_S = \frac{a}{W}$, and all gaps strictly narrower than $1 - a$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, eq. 4)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_gapPresentation (k : ℕ) (hk : 3 ≤ k) : ∃ g : GapPresentation (closure (lowerDigitSet k)) (((k : ℝ) + diameter k) / (1 - diameter k)) (diameter k / (1 - diameter k)), g.lo = 0 ∧ g.hi = diameter k ∧ ∀ n, (g.gaps n).2 - (g.gaps n).1 < 1 - diameter k := by sorry
