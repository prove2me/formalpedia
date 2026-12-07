-- Prove2me | Theorems.hex_28.hex_a8.Thm_BorelGraphMission_borelPartiteDominatingSetSharp
-- name    : BorelGraphMission.borelPartiteDominatingSetSharp
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:15:28.606056+00:00
-- url     : https://prove2.me/theorems/28a8a2d9-d30a-5298-bbd4-4a4b701e5ffc
-- title:
--   Sharpness of the Borel domination palette
-- statement:
--   For every positive $n$ there is a finitely Borel-colorable locally countable Borel digraph of outdegree exactly $n$ at each vertex with no Borel dominating set admitting a proper Borel $n$-coloring.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), sharpness remark after Theorem 4.1, Borel part

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem borelPartiteDominatingSetSharp (n : ℕ) (hn : 0 < n) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n := by sorry

end BorelGraphMission
