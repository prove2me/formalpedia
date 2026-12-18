-- Prove2me | Theorems.hex_ed.hex_55.Thm_BeyondLowerQuota_observation_24_adams_av_simple_thiele
-- name    : BeyondLowerQuota.observation_24_adams_av_simple_thiele
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:02.872567+00:00
-- url     : https://prove2.me/theorems/ed55fab5-0914-53f2-877d-e7828a363464
-- title:
--   Observation 24 — Adams-AV equals the simple Thiele rule $(n\cdot k,1,1/2,1/3,\dots)$ instance by instance
-- statement:
--   For every instance $(A,k)$ with $n$ voters, Adams-AV selects exactly the committees selected by the simple Thiele rule with vector $w=(n\cdot k,1,1/2,1/3,\dots)$.
--
--   Differences from the source: none.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Observation 24, printed p. 29 (PDF p. 30), Appendix B.1

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Observation 24** (arXiv:2606.19968v1, Appendix B.1, printed p. 29, PDF p. 30). For instances
`(A, k)` with `n` voters, Adams-AV is equivalent to the Thiele rule with vector
`w = (n·k, 1, 1/2, 1/3, …)`: both select exactly the same committees. -/
theorem observation_24_adams_av_simple_thiele (E : Election V C) :
    E.adamsAV = E.thieleRule (obs24Weight (Fintype.card V) E.k) := by sorry

end BeyondLowerQuota
