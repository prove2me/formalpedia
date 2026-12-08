-- Prove2me | Theorems.hex_fd.hex_24.Thm_TCS500_Atlas_TCS5969
-- name    : TCS500.Atlas.TCS5969
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:14.035293+00:00
-- url     : https://prove2.me/theorems/fd24a500-1cf5-5b4a-908a-f4d46ed238ed
-- title:
--   Complexity of planar 3-edge-colorability (TCS-5969)
-- statement:
--   Is there a uniform deterministic polynomial-time algorithm that, given a finite simple planar graph $G$, decides whether its edges can be properly colored with three colors?
--
--   The input graph is undirected, without loops or parallel edges, and encoded by an adjacency matrix on the labeled vertex set $[n]$. The planarity promise means it admits a crossing-free embedding in the plane; no embedding is required as input. A proper three-edge-coloring is a function $\chi:E(G)\to\{1,2,3\}$ assigning different colors to any two distinct edges with a common endpoint. Graphs may be disconnected, have bridges or isolated vertices, and need not be regular. A vertex of degree greater than three forces rejection, but no other special degree pattern or augmentation promise is imposed. Running time is worst-case bit time $C(n+1)^k$ for fixed constants on a deterministic Turing machine, with no advice, randomness or oracle. The answer must be exact on every planar input. A total-language version may reject nonplanar encodings, since planarity can itself be tested in polynomial time. This card asks for decision, not for a prescribed structural characterization of all colorable graphs.
--
--   Give a complete Lean-checked proof of a deterministic polynomial-time decision algorithm for all planar inputs, or prove that no such algorithm exists. NP-hardness together with a Lean theorem conditional on P ≠ NP establishes conditional intractability and must be labeled as such; it is not by itself an unconditional refutation. Solving only cubic graphs or graphs admitting a particular augmentation is insufficient.
-- source:
--   TCS-5969, Complexity of planar 3-edge-colorability, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5969. Miriam Goetze; Paul Jungeblut; Torsten Ueckerdt Efficient Recognition of Subgraphs of Planar Cubic Bridgeless Graphs, Question 1, p. 62:1; concluding discussion and Conjecture 15, p. 62:13. https://doi.org/10.4230/LIPIcs.ESA.2022.62. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean (AtlasA.TCS5969).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS5969 :
    AtlasA.TCS5969 := by sorry
