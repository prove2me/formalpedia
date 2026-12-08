-- Prove2me | Theorems.hex_fc.hex_f8.Thm_TCS500_Atlas_TCS6937
-- name    : TCS500.Atlas.TCS6937
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:36.851595+00:00
-- url     : https://prove2.me/theorems/fcf8d1c8-45fb-50a7-920f-5698913bb08e
-- title:
--   Randomized APSP hypothesis for polynomial integer weights (TCS-6937)
-- statement:
--   Is the following hypothesis true?
--
--   $$
--   \forall\varepsilon\in\mathbb Q\cap(0,1]\ \exists c\in\mathbb N_{\ge1}:\ \neg\mathrm{FastAPSP}(c,\varepsilon).
--   $$
--
--    Here $\mathrm{FastAPSP}(c,\varepsilon)$ means that a uniform randomized word-RAM algorithm computes the entire exact distance matrix of every directed $n$-vertex graph with integer edge weights in $[-n^c,n^c]$ and no negative-weight cycle, succeeds with probability at least $2/3$ on each input, and has worst-case time $O(n^{3-\varepsilon})$ over all inputs and coin sequences. The word model and the quantifiers hidden in this definition are specified below. The weight exponent $c$ may depend on $\varepsilon$. This makes explicit the weaker quantifier order stated in the 2026 source; the 2018 source's phrase about sufficiently large $c$ did not specify that dependence.
--
--   For fixed integers $n\ge2$ and $c\ge1$, the vertex set is $[n]=\{1,\ldots,n\}$. The input is $n$ and an $n\times n$ adjacency matrix in vertex order, with a presence flag for each ordered pair and, for each present edge, a signed integer weight $w(u,v)$ satisfying $|w(u,v)|\le n^c$. There is at most one edge per ordered pair; self-loops are allowed. Missing edges are indicated by their flags. The graph is promised to have no directed cycle with negative total weight. Negative edges, zero-weight cycles and ties between shortest paths are allowed. For vertices $u,v$, let $d_G(u,v)$ be the minimum total weight of a finite directed walk from $u$ to $v$, or a separate unreachable symbol $+\infty$ if there is no such walk. The empty walk has weight zero. Under the promise every reachable minimum is attained, $d_G(u,u)=0$, and each finite distance has absolute value at most $(n-1)n^c$. The output consists of these $n^2$ exact integers or unreachable flags in vertex-pair order; listing all path vertices is not required.
--
--   The machine is a word RAM with one fixed finite program. For a fixed integer $a\ge c+4$, its word length on $n$-vertex inputs is $b(n)=\lceil a\log_2(n+1)\rceil$ bits. Each memory address and memory cell is one word. The input is one word for n followed in row-major order by two words for each matrix entry: its zero-or-one presence flag and its signed weight, with zero in the weight word when the flag is zero. The output uses the same row-major order and two words per entry: a zero-or-one finite-distance flag and its signed distance, with zero in the second word for unreachable pairs. Signed integers use two's-complement encoding; distances fit in a constant number of words. Word load, store, copy, comparison, conditional branch, bitwise Boolean operations, shifts, and addition, subtraction and multiplication modulo $2^{b(n)}$ each cost one step. Unsigned quotient and remainder by a nonzero word also cost one step. Division by zero is invalid; shifts by at least $b(n)$ positions return zero. Algorithms may use several words for larger quantities, charging all operations. All accessed addresses must fit in a word. Work memory initially contains zero, and no input-dependent precomputed tables, advice or oracle are supplied. All preprocessing, table construction, memory operations and output writing count toward the time bound. One random instruction yields one fresh independent fair bit in one step. The input graph is fixed before the coins are drawn. Deterministic programs are included by ignoring random bits.
--
--   Precisely, $\mathrm{FastAPSP}(c,\varepsilon)$ asserts the existence of a finite program $A$, an integer word-size factor $a\ge c+4$, and an integer constant $C\ge1$, such that for every integer $n\ge2$ and every promised graph, every run halts within $Cn^{3-\varepsilon}$ steps, and with probability at least $2/3$ its entire output matrix equals $(d_G(u,v))_{u,v\in[n]}$. Correctness is joint for the matrix, rather than a separate bound for each entry. The program, $a$ and $C$ may depend on the fixed $c$ and $\varepsilon$, but not on $n$ or the input graph. There is no requirement to classify or detect inputs that violate the promise. The exponent in the time bound concerns the number $n$ of vertices; the input has $\Theta(n^2)$ words and $O(n^2\log n)$ bits for each fixed $c,a$. Rational $\varepsilon\in(0,1]$ capture every possible fixed positive exponent saving.
--
--   Give a complete, mathematically correct proof checked in Lean of the displayed hypothesis, or of its full logical negation
--
--   $$
--   \exists\varepsilon\in\mathbb Q\cap(0,1]\ \forall c\in\mathbb N_{\ge1}:\ \mathrm{FastAPSP}(c,\varepsilon).
--   $$
--
--    A refutation must therefore establish one common positive exponent saving for every fixed polynomial weight bound; programs and runtime constants may depend on $c$. A proof of the hypothesis must rule out all uniform randomized algorithms in the specified model for a suitable $c$ at each saving $\varepsilon$. A deterministic-only lower bound, a barrier for a particular algorithm or reduction technique, or a truly subcubic algorithm only for one restricted weight regime does not settle the statement. Neither do approximate distances, random input distributions, single-source bounds, distributed round bounds or extra accurate predictions. A subpolynomial-factor improvement over cubic time alone is insufficient. This yes/no target concerns exact APSP algorithms; an unproved APSP hypothesis cannot be assumed as the proof of itself.
-- source:
--   TCS-6937, Randomized APSP hypothesis for polynomial integer weights, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6937. Virginia Vassilevska Williams On Some Fine-Grained Questions in Algorithms and Complexity, Author-hosted ICM 2018 survey. Computational model on PDF pp. 3–4; APSP definition on PDF p. 5; Hypothesis 3 on PDF p. 6. It specifies randomized word-RAM algorithms, O(log n)-bit words, signed weights in [-n^c,n^c], no negative cycles and sufficiently large c, without explicitly ordering c and the exponent improvement. Proceedings chapter later published in May 2019, DOI 10.1142/9789813272880_0188; page locators refer to the checked author PDF. https://people.csail.mit.edu/virgi/eccentri.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/WordGraphs.lean (Atlas500.GroupC.TCS6937).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS6937 :
    Atlas500.GroupC.TCS6937 := by sorry
