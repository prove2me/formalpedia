-- Prove2me | Theorems.hex_63.hex_72.Thm_BorelGraphMission_planeWord_commonSubsequence
-- name    : BorelGraphMission.planeWord_commonSubsequence
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:16:09.725746+00:00
-- url     : https://prove2.me/theorems/63721f34-9de3-5964-8e8f-aaddaab88416
-- title:
--   Ordered finite-field planes share no three-letter subsequence
-- statement:
--   For odd prime $p$, the words listing distinct labeled planes $t^2x+ty+z=a$ over $\mathbb F_p$, ordered by $2tx+y$ and then $x$, have longest common subsequence at most two.
-- source:
--   Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), Lemma 3.1

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem planeWord_commonSubsequence (p : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (a b : ZMod p × ZMod p) (hab : a ≠ b) (r : ℕ)
    (h : CommonSubsequence (planeWord p a) (planeWord p b) r) : r ≤ 2 := by sorry

end BorelGraphMission
