-- Prove2me | Theorems.hex_e3.hex_2d.Thm_BorelGraphMission_boundedOutdegreeTriangular
-- name    : BorelGraphMission.boundedOutdegreeTriangular
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:15:47.380229+00:00
-- url     : https://prove2.me/theorems/e32d29cc-7b5d-5c4d-8ed3-ae148ec03bef
-- title:
--   The triangular Borel vertex-color bound
-- statement:
--   For a locally countable Borel digraph of outdegree at most $n$, finite Borel colorability implies a proper Borel coloring with $(n+1)(n+2)/2$ colors.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorems 1.1 and 4.2

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem boundedOutdegreeTriangular {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable)
    (n : ℕ) (hOutdegree : D.OutdegreeLE n) (hColor : D.FinitelyColorable) :
    D.HasColoring ((n + 1) * (n + 2) / 2) := by sorry

end BorelGraphMission
