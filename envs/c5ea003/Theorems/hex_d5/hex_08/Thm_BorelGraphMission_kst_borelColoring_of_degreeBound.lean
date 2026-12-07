-- Prove2me | Theorems.hex_d5.hex_08.Thm_BorelGraphMission_kst_borelColoring_of_degreeBound
-- name    : BorelGraphMission.kst_borelColoring_of_degreeBound
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:14:50.747618+00:00
-- url     : https://prove2.me/theorems/d508bd15-34f6-5f98-a7d6-5eebf959882e
-- title:
--   Finite degree gives a finite Borel vertex coloring
-- statement:
--   If the underlying undirected graph of a Borel digraph has maximum degree at most $d$, it admits a proper Borel coloring with $d+1$ colors.
-- source:
--   Kechris, Solecki and Todorčević, Borel Chromatic Numbers, Adv. Math. 141 (1999), Proposition 4.6, https://doi.org/10.1006/aima.1998.1771

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u v

theorem kst_borelColoring_of_degreeBound {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (d : ℕ)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ d) :
    D.HasColoring (d + 1) := by sorry

end BorelGraphMission
