-- Prove2me | Theorems.hex_e8.hex_47.Thm_RobertsonSeymour1986_GM5_ExGrid_gridcase
-- name    : RobertsonSeymour1986.GM5.ExGrid.gridcase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:00.571485+00:00
-- url     : https://prove2.me/theorems/e847e336-9235-5fd7-8c47-f1c773d010a4
-- title:
--   Critical linkages that meet a lot yield a grid minor
-- statement:
--   Let $r\ge2$ and let $\mathcal P$ be a linkage of $S$–$T$ paths and $\mathcal Q$ a linkage of $b=|\mathcal Q|$ paths from $S'$ to $T'$, all with inner vertices in $C$. Suppose $\mathcal Q$ is critical with respect to $\mathcal P$: for every edge $e$ used by $\mathcal Q$ but not by $\mathcal P$, the graph $(\bigcup\mathcal P\cup\bigcup\mathcal Q)-e$ has no $b$ disjoint $S'$–$T'$ paths through $C$. If $\mathcal V\subseteq\mathcal P$ and $\mathcal H\subseteq\mathcal Q$ with $|\mathcal H|=N_r+1$, $|\mathcal V|\ge D_r^2\,b$ and every path of $\mathcal V$ meets every path of $\mathcal H$, then $G$ has the $r\times r$ grid as a minor.
--
--   This is the final step of the proof of Theorem 9 of Diestel–Jensen–Gorbunov–Thomassen: Menger cuts at critical edges of one path of $\mathcal H$ order the intersections of $\mathcal V$ with the other paths of $\mathcal H$, producing a grill.
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Theorem 9 (proof, last two pages) with Lemma 8.

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem gridcase (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C S T S' T' : Finset V) (P Q : List (List V)) (hP : IsLinkage G C S T P)
    (hQ : IsLinkage G C S' T' Q)
    (hcrit : ∀ e ∈ edgesL Q, e ∉ edgesL P → ¬ ∃ L : List (List V), L.length = Q.length ∧
      IsLinkage ((pathsGraph (P ++ Q)).deleteEdges {e}) C S' T' L)
    (Vs Hs : List (List V)) (hV : Vs.Sublist P) (hH : Hs.Sublist Q)
    (hmeet : ∀ v ∈ Vs, ∀ q ∈ Hs, ∃ x, x ∈ v ∧ x ∈ q)
    (hHlen : Hs.length = Nrows r + 1) (hVlen : Dcols r ^ 2 * Q.length ≤ Vs.length) :
    IsMinor (grid r) G := by sorry

end RobertsonSeymour1986.GM5.ExGrid
