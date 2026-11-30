-- Prove2me | Theorems.hex_ee.hex_25.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_sharp
-- name    : DirectedGlobalMincut.Sampling.minimal_rooted_min_cuts_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:47:21.106776+00:00
-- url     : https://prove2.me/theorems/ee253dc1-f0b1-5178-a9ce-439d96f4896e
-- title:
--   Exactly $n-1$ minimal rooted minimum cuts in the out-star
-- statement:
--   The bound $n-1$ on the number of inclusion-minimal rooted minimum cuts is attained.
--
--   For every $k\ge0$ there is a digraph $G$ on the $n=k+1$ vertices $\{0,1,\dots,k\}$, with $k$ arcs and root $0$, for which, under unit arc weights, the number of minimal rooted minimum cuts is exactly
--   $$k=n-1 .$$
--   Here a rooted cut is a nonempty $S\subseteq V\setminus\{0\}$, and a rooted minimum cut is *minimal* if it properly contains no other rooted minimum cut.
--
--   The example is the out-star with arcs $0\to i$ for $i=1,\dots,k$. Every rooted cut has in-weight $|S|\ge1$, so the rooted minimum cuts are the singletons $\{i\}$, and each is minimal. This shows that the upper bound in `minimal_rooted_min_cuts_disjoint` cannot be improved, which matters for the union bound in `one_respect_all_minimal_cuts`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2); sharpness of the bound n-1 on the number of inclusion-minimal rooted minimum cuts (out-star example); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem minimal_rooted_min_cuts_sharp (k : ℕ) :
    ∃ G : Graph (k + 1) k,
      (Finset.univ.filter (fun S : Finset (Fin (k + 1)) =>
        IsRootedMinimum G (fun _ => 1) 0 S ∧
        ∀ S', IsRootedMinimum G (fun _ => 1) 0 S' → S' ⊆ S → S' = S)).card = k := by sorry

end DirectedGlobalMincut.Sampling
