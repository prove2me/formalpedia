-- Prove2me | Theorems.hex_fb.hex_c5.Thm_BeyondLowerQuota_observation_2_adams_av_extends_adams
-- name    : BeyondLowerQuota.observation_2_adams_av_extends_adams
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:02.26037+00:00
-- url     : https://prove2.me/theorems/fbc5b0d2-9a9b-5b8b-b484-d3f753b37e7f
-- title:
--   Observation 2 — Adams-AV extends Adams' method
-- statement:
--   On every apportionment instance $(A,k)$, Adams-AV selects exactly the committees that Adams' divisor method $d_A=(0,1,2,\dots)$ returns (with the convention $i/0=\infty$, $i/0>j/0$ for $i>j$, and every way of breaking ties).
--
--   Differences from the source:
--   - encoding: parties P_ℓ and seats a_ℓ(W) → party i = voters with ballot A_i, seats sat W i, quantified over voters i; reason: every party is the party of each of its members; the same family of conditions
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Observation 2, printed p. 6 (PDF p. 7), proof PDF p. 22

import Mathlib
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Observation 2** (arXiv:2606.19968v1, printed p. 6, PDF p. 7; proof PDF p. 22). Adams-AV
extends Adams' method: on every apportionment instance `(A, k)`, the committees selected by
Adams-AV are exactly the committees returned by the divisor method `d_A = (0, 1, 2, …)` (with the
convention `i/0 = ∞` and `i/0 > j/0` for `i > j`, under every way of breaking ties). -/
theorem observation_2_adams_av_extends_adams (E : Election V C) (hE : E.IsApportionment) :
    E.adamsAV = E.divisorMethod adamsDivisor := by sorry

end BeyondLowerQuota
