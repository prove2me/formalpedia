-- Prove2me | Theorems.hex_a8.hex_4b.Thm_BorelGraphMission_freeShiftRankOneNoBaireKernel
-- name    : BorelGraphMission.freeShiftRankOneNoBaireKernel
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:16:54.653688+00:00
-- url     : https://prove2.me/theorems/a84bd1c6-ae04-5ccb-8279-aca4139879d4
-- title:
--   No Baire-property kernel for the rank-one binary shift
-- statement:
--   The rank-one positive-generator digraph on the free binary shift has no kernel with the Baire property.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorem 5.1, negative category clause

import Definitions.hex_96.hex_5b.Def_BorelGraphMissionBernoulli

set_option autoImplicit false

namespace BorelGraphMission
open MeasureTheory

theorem freeShiftRankOneNoBaireKernel :
    ¬ ∃ A : Set (binaryFreePart 1), HasBaireProperty A ∧ (binaryFreeShiftDigraph 1).IsKernel A := by sorry

end BorelGraphMission
