-- Prove2me | Theorems.hex_e7.hex_09.Thm_LearnFairAlloc_kuhn_complete_room_exists
-- name    : LearnFairAlloc.kuhn_complete_room_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:35:45.130589+00:00
-- url     : https://prove2.me/theorems/e709963c-d7a0-5903-b867-00bb62f10935
-- title:
--   Sperner's lemma on the Kuhn-triangulated order simplex
-- statement:
--   Let $d\ge0$ and $M\ge1$, and consider the grid points of the order simplex
--
--   $$\Delta_M=\{y\in\mathbb N^d:\ y_0\le y_1\le\dots\le y_{d-1}\le M\}.$$
--
--   A grid point $y$ cuts $[0,M]$ at $0,y_0,\dots,y_{d-1},M$ into pieces $0,\dots,d$. Let $\ell$ assign to every grid point a label in $\{0,\dots,d\}$ such that a piece which is empty at $y$ (its two cuts coincide) is never the label of $y$ (the Sperner boundary condition).
--
--   Then some Kuhn simplex of level $d$ is fully labelled: there are a base point $x$ and a permutation $\pi$ of the coordinates such that the $d+1$ vertices $x,\ x+e_{\pi(0)},\ x+e_{\pi(0)}+e_{\pi(1)},\dots$ all lie in $\Delta_M$ and carry all labels $0,\dots,d$.
--
--   This is Sperner's lemma for the Kuhn triangulation of the order simplex, the combinatorial core of envy-free cake cutting and of the existence of (almost-)contiguous EF1/EF2 allocations of indivisible goods.
--
--   **Formalization Note** Rooms, validity, completeness and the boundary condition are those of the platform definitions `ContiguousCake597.Approximate.MEM` (the oriented path-following graph of `sperner_path_graph`).
-- source:
--   Bilò et al., Almost Envy-Free Allocations with Connected Bundles, arXiv:1808.09406, Section 5.1-5.2 (Lemma 5.3, Kuhn triangulation (5.2)); used in Liu-Kempe-Micha arXiv:2606.31457v3, Lemma 1, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace LearnFairAlloc

open ContiguousCake597.Approximate.MEM in
/-- Sperner's lemma on the Kuhn triangulation of the order simplex: for every labelling of the grid
points of `{y : y₀ ≤ ⋯ ≤ y_{d-1} ≤ M}` satisfying the Sperner boundary condition, some Kuhn
simplex (room of level `d`) is fully labelled. -/
theorem kuhn_complete_room_exists {d : ℕ} (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (hM : 1 ≤ M)
    (hB : Boundary M lab) : ∃ R : Room d, R.Complete M lab := by sorry

end LearnFairAlloc
