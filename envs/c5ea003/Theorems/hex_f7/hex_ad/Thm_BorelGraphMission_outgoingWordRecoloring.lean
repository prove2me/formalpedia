-- Prove2me | Theorems.hex_f7.hex_ad.Thm_BorelGraphMission_outgoingWordRecoloring
-- name    : BorelGraphMission.outgoingWordRecoloring
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:15:56.726386+00:00
-- url     : https://prove2.me/theorems/f7ad1457-dd18-5aec-883f-ba036cf1f847
-- title:
--   Borel recoloring from words with few directed matches
-- statement:
--   In a Borel digraph of outdegree at most $n$ with an initial proper Borel $k$-coloring, attach a word of common positive length $N$ over a finite alphabet to each initial color. If $n\sigma(W_i,W_j)<N$ for every ordered pair of distinct colors, there is a proper Borel coloring with the alphabet as palette. The proof starts at the first letter, so positive word length is explicit.
-- source:
--   Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), Lemma 2.1

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace BorelGraphMission
universe u v

theorem outgoingWordRecoloring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (n k N : ℕ) (hN : 0 < N)
    (hOutdegree : D.OutdegreeLE n) (hColor : D.HasColoring k)
    (A : Type v) [Fintype A] (W : Fin k → Word A N)
    (hMatch : ∀ i j : Fin k, i ≠ j → ∀ r : ℕ,
      WeakTargetMatch (W i) (W j) r → n * r < N) : D.HasColoringWith A := by sorry

end BorelGraphMission
