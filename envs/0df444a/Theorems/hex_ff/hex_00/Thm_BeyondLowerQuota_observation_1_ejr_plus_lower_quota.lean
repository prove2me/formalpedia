-- Prove2me | Theorems.hex_ff.hex_00.Thm_BeyondLowerQuota_observation_1_ejr_plus_lower_quota
-- name    : BeyondLowerQuota.observation_1_ejr_plus_lower_quota
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:49.836432+00:00
-- url     : https://prove2.me/theorems/ff002ef4-4dc5-5149-a451-db2db58cdcef
-- title:
--   Observation 1 — on apportionment instances EJR+ is equivalent to apportionment lower quota
-- statement:
--   Let $(A,k)$ be an apportionment instance and $W\subseteq C$. Then $W$ satisfies EJR+ if and only if every party $P_\ell$ receives $a_\ell(W)\ge\lfloor q(P_\ell)\rfloor$ seats.
--
--   Differences from the source:
--   - generalization: an outcome W of an apportionment rule (|W| = k) → every W ⊆ C; reason: the proof (PDF p. 22) argues for an arbitrary committee and uses no size bound; it specializes to outcomes of size k
--   - encoding: parties P_ℓ and seats a_ℓ(W) → party i = voters with ballot A_i, seats sat W i, quantified over voters i; reason: every party is the party of each of its members; the same family of conditions
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Observation 1, printed p. 5 (PDF p. 6), proof PDF p. 22

import Mathlib
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Observation 1** (arXiv:2606.19968v1, printed p. 5, PDF p. 6; proof PDF p. 22). For
apportionment instances, EJR+ is equivalent to apportionment lower quota: a set `W ⊆ C` of an
apportionment instance satisfies EJR+ if and only if every party `P_ℓ` has `a_ℓ(W) ≥ ⌊q(P_ℓ)⌋`. -/
theorem observation_1_ejr_plus_lower_quota (E : Election V C) (hE : E.IsApportionment)
    (W : Finset C) : E.EJRPlus W ↔ E.AppLowerQuota W := by sorry

end BeyondLowerQuota
