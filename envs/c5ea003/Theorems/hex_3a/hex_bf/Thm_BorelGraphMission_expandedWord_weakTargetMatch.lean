-- Prove2me | Theorems.hex_3a.hex_bf.Thm_BorelGraphMission_expandedWord_weakTargetMatch
-- name    : BorelGraphMission.expandedWord_weakTargetMatch
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:16:38.288479+00:00
-- url     : https://prove2.me/theorems/3abf37c8-5549-5e42-b2c7-f7c09b0526ef
-- title:
--   Directed matches in the expanded words
-- statement:
--   After substituting ordered plane words for the labels in the periodic run words, any match between distinct expanded words with strictly increasing source positions and weakly increasing target positions has length less than $7M$.
-- source:
--   Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), Lemma 3.3

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem expandedWord_weakTargetMatch (p k : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (i j : Fin k) (hij : i ≠ j) (r : ℕ)
    (h : WeakTargetMatch (expandedWord p k hp.pos i) (expandedWord p k hp.pos j) r) :
    r < 7 * runWordLength (p ^ 2) k := by sorry

end BorelGraphMission
