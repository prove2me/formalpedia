-- Prove2me | Theorems.hex_2d.hex_d5.Thm_BorelGraphMission_existsBorelPartiteDominatingSet
-- name    : BorelGraphMission.existsBorelPartiteDominatingSet
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:15:16.409058+00:00
-- url     : https://prove2.me/theorems/2dd5a285-e9a3-5162-b005-040ee908e190
-- title:
--   Borel dominating sets with an $(n+1)$-coloring
-- statement:
--   A locally countable Borel digraph of outdegree at most $n$ with finite Borel chromatic number has a Borel dominating set whose induced graph admits a proper Borel $(n+1)$-coloring.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorem 4.1

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem existsBorelPartiteDominatingSet {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable)
    (n : ℕ) (hOutdegree : D.OutdegreeLE n) (hColor : D.FinitelyColorable) :
    D.HasBorelPartiteDominatingSet (n + 1) := by sorry

end BorelGraphMission
