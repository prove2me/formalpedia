-- Prove2me | Theorems.hex_a4.hex_97.Thm_BorelGraphMission_runWord_commonSubsequence
-- name    : BorelGraphMission.runWord_commonSubsequence
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:16:24.79698+00:00
-- url     : https://prove2.me/theorems/a497ab6a-6535-5646-96ad-0258306b4fce
-- title:
--   Common subsequences of the periodic run words
-- statement:
--   For distinct indices of the periodic words of total length $M$ over $B$ labels with successive run lengths given by powers of $H=4B$, the longest common subsequence has length at most $M/B+2M/H$. When the indices are distinct, both divisions are exact.
-- source:
--   Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), Lemma 3.2

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem runWord_commonSubsequence (B k : ℕ) (hB : 0 < B) (i j : Fin k) (hij : i ≠ j)
    (r : ℕ) (h : CommonSubsequence (runWord B k hB i) (runWord B k hB j) r) :
    r ≤ runWordLength B k / B + 2 * runWordLength B k / (4 * B) := by sorry

end BorelGraphMission
