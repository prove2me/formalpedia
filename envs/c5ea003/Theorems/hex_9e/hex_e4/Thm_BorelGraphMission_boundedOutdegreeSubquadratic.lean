-- Prove2me | Theorems.hex_9e.hex_e4.Thm_BorelGraphMission_boundedOutdegreeSubquadratic
-- name    : BorelGraphMission.boundedOutdegreeSubquadratic
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:13:37.498805+00:00
-- url     : https://prove2.me/theorems/9ee4ad3b-f64a-54f4-a251-f7c355e711a1
-- title:
--   Subquadratic coloring of bounded-outdegree Borel digraphs
-- statement:
--   There is an absolute constant $C>0$ such that every loopless Borel digraph of outdegree at most $n\ge1$ with finite Borel chromatic number admits a proper Borel coloring with at most $Cn^{3/2}$ colors. Incoming degrees may be arbitrary.
-- source:
--   Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), Theorem 1.1

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace BorelGraphMission
universe u v

theorem boundedOutdegreeSubquadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (D : Digraph X),
        D.IsBorel → D.OutdegreeLE n → D.FinitelyColorable →
        ∃ k : ℕ, D.HasColoring k ∧ (k : ℝ) ≤ C * Real.rpow (n : ℝ) (3 / 2 : ℝ) := by sorry

end BorelGraphMission
