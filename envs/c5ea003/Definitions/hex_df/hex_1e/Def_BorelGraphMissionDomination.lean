-- Prove2me | Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination
-- name    : BorelGraphMissionDomination
-- status  : Definition
-- author  : @username
-- created : 2026-12-07T08:12:49.831096+00:00
-- url     : https://prove2.me/theorems/df1e8c9c-bce4-5abb-9504-c31d38935b59
-- title:
--   Borel partite dominating sets
-- statement:
--   A Borel dominating set is equipped with a finite proper Borel coloring of its induced digraph.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), §2 and Theorem 4.1

import Definitions.hex_ac.hex_2b.Def_BorelGraphMissionCore



namespace BorelGraphMission

universe u


def Digraph.HasBorelPartiteDominatingSet {X : Type u} [MeasurableSpace X]
    (D : Digraph X) (r : ℕ) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧ (D.induce A).HasColoring r ∧
    ∀ x, D.ReachesWithin x A 1



















end BorelGraphMission


