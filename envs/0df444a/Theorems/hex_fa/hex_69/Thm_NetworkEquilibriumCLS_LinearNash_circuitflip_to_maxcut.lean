-- Prove2me | Theorems.hex_fa.hex_69.Thm_NetworkEquilibriumCLS_LinearNash_circuitflip_to_maxcut
-- name    : NetworkEquilibriumCLS.LinearNash.circuitflip_to_maxcut
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:46.44956+00:00
-- url     : https://prove2.me/theorems/fa691e83-0ac6-5fe9-8e9b-ba2368a5539c
-- title:
--   Circuit-Flip reduces to local Max-Cut (Schäffer–Yannakakis; FKLMPS Theorem 4)
-- statement:
--   **Circuit-Flip reduces to local Max-Cut** (Schäffer & Yannakakis, *Simple local search problems that are hard to solve*, SIAM J. Comput. 20 (1991), PLS-completeness of Max-Cut under the flip neighbourhood; proof via the Node-Max-Cut special case in Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos & Skoulakis, arXiv:1911.08704v2, Theorem 4, PDF p.10, with all details in Appendix C, PDF pp.26–48).
--
--   Let Circuit-Flip be the problem: given a feedback-free Boolean circuit $C$ with $N$ inputs and $m$ outputs, find an input $s$ with $C(s)\ge C(s')$ for every $s'$ at Hamming distance one from $s$, where $C(s)=\sum_j 2^j y_j(s)$. Let Max-Cut/Flip be the problem: given $n$ and nonnegative integer weights $w_{ij}$ ($i<j$), find $b\in\{0,1\}^n$ such that the cut value
--   $$\operatorname{cut}_w(b)=\sum_{i<j,\ b_i\neq b_j} w_{ij}$$
--   does not increase when any single $b_q$ is flipped.
--
--   Then Circuit-Flip is polynomial-time search reducible to Max-Cut/Flip: from $C$ one builds in polynomial time a weighted graph $G_C$ such that from **every** locally maximal cut of $G_C$ a locally optimal input of $C$ is read off in polynomial time.
--
--   FKLMPS build $G_C$ with the flip-flop architecture: two copies $C_A,C_B$ of a circuit-computing gadget simulating $C$ on inputs $I_A,I_B$, a comparator of the values $\mathrm{Val}_A,\mathrm{Val}_B$ storing its result in a Flag vertex, and copy and equality gadgets writing $\mathrm{Next}_B$ into $I_A$ (or $\mathrm{Next}_A$ into $I_B$); at every local optimum $I_B$ is a locally optimal input of $C$ (proof of Theorem 4, PDF p.33). All their edge weights are products $w_uw_v$ of vertex weights, so the instance is in particular a Max-Cut instance (§2, PDF p.5).
--
--   **Formalization Note** Circuit-Flip is `circuitFlipSearch`; Max-Cut/Flip is `maxcutSearch`, whose weight matrix $w : \mathrm{Fin}\,n\to\mathrm{Fin}\,n\to\mathbb N$ is read on its upper triangle. Reductions are `SearchReduces` (= `CardinalMatching.SearchReduces`).
-- source:
--   Schaffer, Yannakakis, Simple local search problems that are hard to solve, SIAM J. Comput. 20(1) (1991) 56-87 (Max-Cut/Flip PLS-complete); proof followed: Fotakis et al., Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, Theorem 4 (PDF p.10), Appendix C (Lemmas 3-16, Theorems 7-9; proof of Theorem 4 on PDF p.33), PDF pp.26-48

import Mathlib
import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem circuitflip_to_maxcut : SearchReduces circuitFlipSearch maxcutSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
