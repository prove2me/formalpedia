-- Prove2me | Theorems.hex_e6.hex_73.Thm_TCS500_Atlas_TCS7227
-- name    : TCS500.Atlas.TCS7227
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:43.868406+00:00
-- url     : https://prove2.me/theorems/e673fc8c-0b7e-5a61-aedc-5c63e790cfe8
-- title:
--   Conforti–Cornuéjols conjecture (TCS-7227)
-- statement:
--   Does every finite clutter with the packing property have the max-flow min-cut property? Equivalently, if every deletion/contraction minor satisfies unweighted integral packing–covering equality, must weighted integral packing–covering equality hold for every nonnegative integer weight vector?
--
--   A clutter $\mathcal C$ on a finite ground set $E$ is a family of subsets of $E$, no one properly containing another. Its original members are nonempty; the empty family is allowed. A cover is a set $T\subseteq E$ meeting every member, and $\tau(\mathcal C)$ is its minimum cardinality. A packing is a family of pairwise disjoint members; $\nu(\mathcal C)$ is its maximum cardinality. Deleting an element removes it from the ground set and discards all members containing it. Contracting an element removes it from the ground set and from every member, then keeps only inclusion-minimal members. A minor is obtained by any finite sequence of these operations, including the empty sequence. The packing property is $\tau(\mathcal D)=\nu(\mathcal D)$ for every minor $\mathcal D$. For the empty family both numbers are zero. For the degenerate minor $\{\varnothing\}$, set both numbers to $+\infty$: no cover exists and arbitrarily many copies of the empty member can be packed. These conventions give no obstruction from degenerate minors. For an original clutter and capacities $w\in\mathbb Z_{\ge0}^{E}$, define
--
--   $$
--   \tau_w(\mathcal C)=\min\left\{\sum_{e\in T}w_e:T\subseteq E\text{ is a cover}\right\},\qquad \nu_w(\mathcal C)=\max\left\{\sum_{F\in\mathcal C}y_F:y\in\mathbb Z_{\ge0}^{\mathcal C},\ \sum_{F\ni e}y_F\le w_e\text{ for every }e\in E\right\}.
--   $$
--
--    Multiplicities $y_F$ allow repeated packed members, and every copy consumes one unit of capacity at each of its elements. Both optima are finite because original members are nonempty. The max-flow min-cut (MFMC) property is equality of these optima for every nonnegative integer capacity vector; the weights and ground-set size have no fixed upper bound.
--
--   Give a complete mathematically correct proof checked in Lean of the universal implication, or of its logical negation. An affirmative answer must establish $\tau_w(\mathcal C)=\nu_w(\mathcal C)$ for every clutter with the packing property and every nonnegative integer vector $w$. A negative answer must exhibit a finite clutter and such a vector with $\tau_w(\mathcal C)>\nu_w(\mathcal C)$, and verify the packing property for every minor. A finite census, a proper subclass theorem, or fractional duality alone is insufficient.
-- source:
--   TCS-7227, Conforti–Cornuéjols conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7227. Alexander Schrijver Combinatorial Optimization: Polyhedra and Efficiency, Volume C, Survey Question 68; Chapter 79 on packing and Mengerian hypergraphs https://homepages.cwi.nl/~lex/co/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Combinatorics.lean (Atlas500.B.tcs7227).

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS7227 :
    Atlas500.B.tcs7227 := by sorry
