-- Prove2me | Theorems.hex_a6.hex_23.Thm_BorelGraphMission_existsBorelQuasiKernel
-- name    : BorelGraphMission.existsBorelQuasiKernel
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:13:23.292631+00:00
-- url     : https://prove2.me/theorems/a62329f5-b7c7-5cf6-b634-e73ca7e77e79
-- title:
--   Borel quasi-kernels for finitely colorable digraphs
-- statement:
--   Every locally countable Borel digraph with finite Borel chromatic number has a Borel independent set reached by a directed path of length at most two from every vertex.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorems 1.2 and 3.1

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem existsBorelQuasiKernel {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable)
    (hColor : D.FinitelyColorable) :
    ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A := by sorry

end BorelGraphMission
