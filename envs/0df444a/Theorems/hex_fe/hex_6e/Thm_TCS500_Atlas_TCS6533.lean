-- Prove2me | Theorems.hex_fe.hex_6e.Thm_TCS500_Atlas_TCS6533
-- name    : TCS500.Atlas.TCS6533
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.5501+00:00
-- url     : https://prove2.me/theorems/fe6e37ef-63d3-5d80-bb13-53209ebe8945
-- title:
--   NL versus UL (TCS-6533)
-- statement:
--   Is $\mathrm{NL}=\mathrm{UL}$? Equivalently, do there exist one nondeterministic Turing machine $M$ and constants $C,D,k\in\mathbb N_{\ge1}$ such that, on every explicitly encoded directed-reachability input $x=(G,s,t)$ of bit length $N$, every computation branch halts within $D(N+2)^k$ steps and visits at most $C\lceil\log_2(N+2)\rceil$ work-tape cells, and
--
--
--   $$
--   \#\{\text{accepting computation branches of }M(x)\}=
--   \begin{cases}1,&t\text{ is reachable from }s\text{ in }G,\\0,&\text{otherwise}?\end{cases}
--   $$
--
--
--   The constants and machine are independent of the input. Unreachable and malformed inputs must have no accepting branch.
--
--   The vertex set is $[n]=\{1,\ldots,n\}$, with $n\ge1$. Use a self-delimiting explicit binary list of all vertices and all directed edges, together with $s,t\in[n]$. In particular, isolated vertices are represented and $N\ge n$; a binary vertex count is not a succinct description of an exponentially large graph. Edges are ordered pairs of vertices. Self-loops are allowed, and repeated edge entries may be interpreted as the same edge. A directed path from $s$ to $t$ follows the listed edge directions, and the length-zero path is allowed when $s=t$. No planarity, acyclicity, bounded-degree or unique-path promise is present. Invalid list structure or out-of-range vertices make the encoding malformed. Validity is deterministically checkable in logarithmic space, by rescanning the input if needed. Explicit adjacency lists, edge lists and adjacency matrices are interchangeable here through deterministic logarithmic-space reductions of polynomial output length.
--
--   The machine has a finite description with a fixed finite nondeterministic transition relation, one two-way read-only input tape bounded by endmarkers, and a fixed number of initially blank read/write work tapes over finite alphabets. Heads use ordinary Turing-machine moves. The space bound counts all distinct work-tape cells visited on a branch, including blank cells crossed, counters and every temporary record. Input cells and finite control do not count. The output is acceptance or rejection. No advice, randomness, oracle, writable input, catalytic tape or other uncharged storage is available. Every branch, including a rejecting branch, obeys the same polynomial clock and logarithmic-space bounds.
--
--   A computation branch is a complete sequence of transition choices from the initial configuration to halting. Two sequences that merge into the same configuration still count as distinct branches. The condition counts successful computations, not distinct accepting configurations, output values, graph paths or certificates after identifying equivalent strings. Rejecting branches need not be unique. The machine is not required to output the graph path or to behave deterministically.
--
--   For languages of binary strings, $\mathrm{NL}$ is acceptance by nondeterministic machines under these time and space bounds, allowing any positive number of accepting branches on a yes input and none on a no input. The subclass $\mathrm{UL}$ requires at most one accepting branch on every input, hence exactly one on a yes input. A polynomial all-branch clock is the usual equivalent convention for logarithmic-space acceptance. The class equality quantifies separately over languages and machines: every language in NL must have some UL machine. It does not additionally require an effective compiler mapping descriptions of arbitrary NL machines to UL machines.
--
--   Directed reachability is NL-complete under deterministic logarithmic-space many-one reductions. Such reductions preserve the answer and can be composed with a UL machine by deterministically recomputing required output bits; this does not add accepting branches. Its membership in UL therefore implies $\mathrm{NL}\subseteq\mathrm{UL}$; the reverse inclusion follows from the definitions.
--
--   Give a complete Lean-checked proof or refutation of $\mathrm{NL}=\mathrm{UL}$ for the specified uniform model. An affirmative reachability construction must supply one machine and fixed constants and establish its exact accepting-branch count, correctness on all inputs, and every-branch time and space bounds. A negative answer must prove that some NL language is outside UL, equivalently exclude every proposed reachability machine with these guarantees; the class/reachability equivalence must be justified if used. The graph itself may have arbitrarily many paths, so a promise of a unique graph path cannot replace the required algorithmic unambiguity. A larger-space simulation, nonuniform advice, catalytic memory, an oracle, an unproved hardness assumption or a lower bound only for a restricted isolation procedure does not settle the exact question. No approximate branch count or resource estimate is accepted.
-- source:
--   TCS-6533, NL versus UL, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6533. Klaus Reinhardt; Eric Allender Making Nondeterminism Unambiguous, FOCS 1997 precursor; author manuscript 31 March 1999; SICOMP 29(4), 1118–1131, 2000. §2, Lemma 2.1, Theorem 2.2 and Corollary 2.3. https://people.cs.rutgers.edu/~allender/papers/nlul.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS6533).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6533 :
    AtlasA.TCS6533 := by sorry
