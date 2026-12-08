-- Prove2me | Theorems.hex_f5.hex_a6.Thm_TCS500_Atlas_TCS6080
-- name    : TCS500.Atlas.TCS6080
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:48:52.67513+00:00
-- url     : https://prove2.me/theorems/f5a65699-9927-59a8-9e45-15453aabda1f
-- title:
--   Linear-round weighted APSP in CONGEST (TCS-6080)
-- statement:
--   For every fixed integer $b\ge1$, does there exist a uniform randomized CONGEST algorithm and a constant $C_b$ that, on every connected simple undirected $n$-vertex graph with integer edge weights in $\{0,\ldots,n^b\}$, outputs all exact weighted distances at their respective vertices within $C_b n$ communication rounds, with probability at least $2/3$ that all outputs are correct simultaneously?
--
--   The bound must hold on every execution, for all $n\ge2$. “Linear” means $O(n)$ with no factor growing with $n$; a bound $\widetilde O(n)=O(n\,\operatorname{polylog} n)$ does not meet the target.
--
--   The communication network is the input graph $G=(V,E,w)$. It has $n\ge2$ vertices, no loops or parallel edges, is connected, and has nonnegative integer edge weights. For a fixed $b$, each weight lies between 0 and $n^b$ inclusive and is represented in binary. A vertex is a processor with a unique identifier in $\{1,\ldots,n\}$. It initially knows $n$, $b$, its own identifier, the identifiers of its neighbors and the weights of its incident edges, but no other part of the topology or other edge weights. The requirement holds for all labelled graphs and therefore all assignments of these identifiers. The usual polynomial-size identifier range is equivalent for this target because identifiers can be renamed in $O(n)$ rounds.
--
--   Computation is synchronous. In each round each endpoint of each edge can send the other endpoint a message of at most $B_b\lceil\log_2(n+1)\rceil$ bits, for a fixed constant $B_b$. Both directions operate independently and different neighbors may receive different messages. All messages sent in a round arrive before the next round. Communication is allowed only along edges of $G$; there are no additional links between non-neighbors. Edge weights affect shortest-path lengths, not message latency or bandwidth. Local storage and finite local computation are unrestricted and uncharged; only the number of communication rounds is counted. The local rules form one finite, computable program, fixed for all $n$ and inputs, with no topology-dependent advice or preprocessing.
--
--   Randomized processors use independent private fair random bits. For every fixed graph, weights and identifier assignment, probability is over these bits. By the prescribed worst-case round deadline every processor must halt and produce its output; an invalid or incomplete output counts as failure. The success event requires all vertices' entire distance tables to be correct in the same execution, with probability at least $2/3$. Deterministic algorithms are included as a special case. No average over graphs or identifier assignments is used.
--
--   For vertices $u,v$, define
--
--
--   $$
--   d_G(u,v)=\min_{P:u\leadsto v}\sum_{e\in P}w(e),\qquad d_G(u,u)=0.
--   $$
--
--
--   The minimum may be taken over simple paths, since weights are nonnegative. Each vertex $v$ must output the labelled table $\{(u,d_G(u,v)):u\in V\}$. Distances are finite integers of at most $(n-1)n^b$; zero-weight edges and equal-length alternative paths are allowed. The output is the exact distance table, without a requirement to list every path. Output and retained local tables are local memory, not extra communication channels.
--
--   The constants, bandwidth bound and program may depend on $b$, but not on $n$, graph density, diameter, individual weights or the random choices. At most $C_b n$ rounds are allowed on every execution. There is no message-count bound beyond the per-edge per-round bandwidth. The source's linear-time question is retained literally. The explicit bounded-error convention uses one fixed constant global success probability; it does not impose an additional failure probability tending to zero with $n$. The source's nonnegative polynomially bounded integer-weight setting includes the zero-weight edges used in its lower-bound example.
--
--   The proposition's negation says that for some fixed $b$, no such uniform bounded-error algorithm has a linear worst-case round bound on all instances. It does not demand an $\Omega(n^{1+\delta})$ lower bound for a fixed positive $\delta$; a rigorously unavoidable unbounded logarithmic or slower factor could already refute linear time. The notation $\widetilde O(n)$ suppresses polylogarithmic factors and therefore must not be read as $O(n)$.
--
--   Give a complete Lean-checked proof or refutation of the stated linear-round existence proposition. A positive answer must give, for every fixed weight exponent $b$, a uniform protocol with the stated bandwidth, worst-case $C_b n$ deadline and simultaneous exact correctness probability at least $2/3$ on every input. A negative answer must rule out every such protocol for at least one fixed $b$, preserving the communication and randomness conventions. A near-linear bound with an unbounded factor, approximate distances, a result only for unweighted graphs, a deterministic-only lower bound, or an algorithm with communication links outside the input graph is insufficient. Neither an expected-time bound alone nor a per-vertex success probability alone supplies the stated guarantee. The target is exact asymptotic linearity; numerical error tolerance does not apply.
-- source:
--   TCS-6080, Linear-round weighted APSP in CONGEST, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6080. Censor-Hillel, Keren; Khoury, Seri; Paz, Ami Quadratic and Near-Quadratic Lower Bounds for the CONGEST Model, DISC 2017, article 10; §4.1, Theorem 9 (linear lower bound); §4.2, Theorem 10 and Lemma 11 (fixed two-party partition limitation); §5, p.10:12, literal linear-time question. https://doi.org/10.4230/LIPIcs.DISC.2017.10. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean (AtlasA.TCS6080).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6080 :
    AtlasA.TCS6080 := by sorry
