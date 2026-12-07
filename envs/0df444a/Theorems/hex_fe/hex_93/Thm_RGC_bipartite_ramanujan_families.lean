-- Prove2me | Theorems.hex_fe.hex_93.Thm_RGC_bipartite_ramanujan_families
-- name    : RGC.bipartite_ramanujan_families
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T11:52:56.606096+00:00
-- url     : https://prove2.me/theorems/fe934d0f-3bbd-528d-9aff-28baa4002db9
-- title:
--   Bipartite Ramanujan graphs of every degree, in arbitrarily many vertices (MSS 2015)
-- statement:
--   **Milestone 3.** For every degree $d \ge 3$ and every size bound $N$ there exists a finite bipartite $d$-regular Ramanujan graph on at least $N$ vertices.
--
--   This resolves Lubotzky's problem (1994) in the bipartite case: infinite families of Ramanujan graphs of every degree greater than two exist, constructed by iterating signed 2-lifts of the complete bipartite graph starting from the Marcus--Spielman--Srivastava signing theorem (Milestone 2). The non-bipartite case remains open and is exactly what the goal conjecture would deliver.
-- source:
--   A. W. Marcus, D. A. Spielman, N. Srivastava, "Interlacing families I: Bipartite Ramanujan graphs of all degrees", Annals of Mathematics 182 (2015), 307-325, https://arxiv.org/abs/1304.4132.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
open scoped Classical

namespace RGC

/-- **Infinite bipartite Ramanujan families of every degree** (Marcus--Spielman--Srivastava,
2015). For every degree `d ≥ 3` and every size bound `N` there is a bipartite
`d`-regular Ramanujan graph on at least `N` vertices. -/
theorem bipartite_ramanujan_families (d : ℕ) (hd : 3 ≤ d) (N : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α),
      G.IsRegularOfDegree d ∧ G.IsBipartite ∧ IsRamanujanGraph d G ∧ N ≤ Fintype.card α := by
  sorry

end RGC
