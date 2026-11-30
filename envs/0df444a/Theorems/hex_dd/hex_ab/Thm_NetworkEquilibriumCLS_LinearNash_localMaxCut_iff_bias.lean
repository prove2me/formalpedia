-- Prove2me | Theorems.hex_dd.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_iff_bias
-- name    : NetworkEquilibriumCLS.LinearNash.localMaxCut_iff_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:53.720244+00:00
-- url     : https://prove2.me/theorems/ddab1766-d22d-4a70-8a7e-b48eb86f9b2f
-- title:
--   Local Max-Cut optimality, vertex by vertex
-- statement:
--   Let $w$ be the weight matrix of a Max-Cut instance on vertices $\{0,\dots,n-1\}$, let $W_{qr}$ be its symmetric edge weight, and let $b$ be a cut (an assignment of a side $b_q\in\{0,1\}$ to each vertex). Then $b$ is a local optimum of Max-Cut (no single-vertex flip increases the cut value) if and only if, for every vertex $q$,
--
--   $$\sum_{r:\, b_r = b_q} W_{qr} \;\le\; \sum_{r:\, b_r \ne b_q} W_{qr}.$$
--
--   In the language of bias: at a local optimum no vertex experiences positive bias, from the set of all its neighbours, toward the side opposite to the one it occupies. This vertex-by-vertex form underlies every gadget argument in reductions to Max-Cut and Node-Max-Cut.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, Appendix C.1, p.27 (Definition (Bias)) and its use throughout Appendix C (e.g. proof of Lemma 10, p.33-34)

import Mathlib
import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
open Finset

theorem NetworkEquilibriumCLS.LinearNash.localMaxCut_iff_bias {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool) :
    NetworkEquilibriumCLS.LinearNash.LocalMaxCut w b ↔ ∀ q, ∑ r ∈ univ.filter (fun r => b r = b q), NetworkEquilibriumCLS.LinearNash.symW w q r ≤
      ∑ r ∈ univ.filter (fun r => b r ≠ b q), NetworkEquilibriumCLS.LinearNash.symW w q r := by sorry
