-- Prove2me | Theorems.hex_50.hex_b8.Thm_BorelGraphMission_finitePartiteDominatingSet
-- name    : BorelGraphMission.finitePartiteDominatingSet
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:15:38.659875+00:00
-- url     : https://prove2.me/theorems/50b81494-3369-530e-8908-86f33451c287
-- title:
--   The finite domination palette
-- statement:
--   For $n\ge2$, every finite digraph of outdegree at most $n$ has a dominating set with a proper $n$-coloring.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), sharpness remark after Theorem 4.1, finite part

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination

set_option autoImplicit false

namespace BorelGraphMission
universe u

theorem finitePartiteDominatingSet {X : Type u} [Finite X]
    (D : Digraph X) (n : ℕ) (hn : 2 ≤ n) (hOutdegree : D.OutdegreeLE n) :
    ∃ (A : Set X) (c : A → Fin n),
      (∀ x y : A, D.Arc x.val y.val → c x ≠ c y) ∧
      ∀ x, D.ReachesWithin x A 1 := by sorry

end BorelGraphMission
