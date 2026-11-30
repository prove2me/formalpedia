-- Prove2me | Theorems.hex_ea.hex_2e.Thm_DirectedGlobalMincut_Sampling_rooted_min_cut_exists
-- name    : DirectedGlobalMincut.Sampling.rooted_min_cut_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:49.829452+00:00
-- url     : https://prove2.me/theorems/ea2e7656-99d1-53ef-8903-2e371ec15bd0
-- title:
--   For $n\ge2$ a rooted minimum cut and a minimal one exist
-- statement:
--   Rooted minimum cuts exist, and so do inclusion-minimal ones.
--
--   Let $G=(V,E)$ be a digraph on $n\ge2$ vertices with root $r$ and arbitrary real arc weights $w$. Then:
--
--   1. there is a rooted cut $S$ (nonempty, $r\notin S$) minimizing $w(\delta^-(S))$ over all rooted cuts;
--   2. there is a rooted minimum cut that properly contains no other rooted minimum cut.
--
--   This guarantees that the rooted minimum cut value $\lambda_r$ of Section 2 is attained and that the family $\mathcal M$ of minimal rooted minimum cuts, used in `one_respect_all_minimal_cuts` and `simultaneous_one_respecting_arborescence`, is nonempty. Hence those results always say something about at least one rooted minimum cut.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cut value lambda_r, p. 2): existence of a rooted minimum cut and of an inclusion-minimal one whenever n >= 2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem rooted_min_cut_exists {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hn : 2 ≤ n) :
    (∃ S, IsRootedMinimum G w r S) ∧
    (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
        ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).Nonempty := by sorry

end DirectedGlobalMincut.Sampling
