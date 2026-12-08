-- Prove2me | Theorems.hex_e3.hex_78.Thm_TCS500_Atlas_TCS6624
-- name    : TCS500.Atlas.TCS6624
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:30.596235+00:00
-- url     : https://prove2.me/theorems/e3781db0-8a23-554d-9acb-a16c37f10cff
-- title:
--   Constant-factor edit-distance approximation in \(O(n\operatorname{polylog} n)\) time (TCS-6624)
-- statement:
--   Do there exist absolute real constants $C\geq1$, $K>0$, $d\geq0$, an integer word-size constant $B\geq3$, and one uniform classical randomized algorithm $A$ such that for every integer $n\geq1$ and all explicitly given $x,y\in\{0,1,\ldots,n^2+1\}^n$, every execution uses at most
--
--
--   $$
--   Kn\bigl(\log_2(n+2)\bigr)^d
--   $$
--
--
--   word-RAM instructions and its integer output $D$ satisfies
--
--
--   $$
--   \Pr\bigl[\operatorname{ED}(x,y)\leq D\leq C\operatorname{ED}(x,y)\bigr]\geq\frac23?
--   $$
--
--
--   The constants and program are chosen once for all input lengths and all pairs. The distance is unit-cost Levenshtein distance; the probability is over the algorithm’s internal randomness on that fixed pair.
--
--   Write $\Sigma_n=\{0,1,\ldots,n^2+1\}$. The input is $n\geq1$ followed by two arrays of $n$ symbols from $\Sigma_n$, stored in consecutive memory cells with one symbol per word. Binary strings and strings over any fixed alphabet are included after relabeling. The arrays are explicitly present; there is no compressed representation, access oracle, preprocessed database or promised input distribution.
--
--   The distance $\operatorname{ED}(x,y)$ is the minimum number of single-symbol insertions, deletions and substitutions that transform $x$ into $y$. Inserted and substituted symbols belong to $\Sigma_n$, and intermediate strings may have any finite length. Each operation has cost one; leaving an equal symbol unchanged has cost zero. No transpositions, block moves, variable symbol weights or affine gap penalties are allowed. A substitution costs one, not two. The optimum is an integer between zero and $n$.
--
--   The word length is $w=B\lceil\log_2(n+2)\rceil$ bits, with one fixed integer $B\geq3$ for the algorithm. A word represents an unsigned integer from $0$ to $2^w-1$; memory addresses are words and all cells outside the given input are initially zero. The machine has a fixed finite instruction sequence and fixed integer constants, independent of $n,x,y$. The unit-cost instructions are random-access reads or writes of one word, comparisons, conditional branches, bitwise Boolean operations, logical shifts, addition, subtraction and multiplication modulo $2^w$, and integer quotient or remainder with a nonzero word divisor. Shifts fill with zeros and discard overflow; a shift amount at least $w$ gives zero. Address calculations obey the same costs. Larger integers occupy several words and require several charged instructions. No arbitrary-precision arithmetic, advice, oracle or quantum instruction is available.
--
--   One fresh independent uniform $w$-bit random word costs one instruction; its individual bits are independent fair bits, and different draws are independent. All preprocessing, memory operations, random draws and output writing count toward the bound. The output is an integer in signed binary notation. Only its value is requested, not a sequence of edits. Every execution must terminate within the stated bound, including those that produce an incorrect estimate. An incorrect execution may return an integer outside the interval. The success guarantee is separate for every pair, not an average over an input distribution.
--
--   The quantifier order is $\exists C,K,d,B,A\;\forall n,x,y$, followed by the displayed probability and all-execution time requirements. Neither the approximation factor nor the logarithmic exponent may grow with $n$. There is no promise that the distance is large or positive. In particular, when $x=y$, successful output must be zero. There is no additive error. The shorthand $O(n\operatorname{polylog}n)$ refers exactly to one bound of the displayed form with fixed $K,d$, not to $n^{1+\eta}$ for each fixed $\eta>0$ or to an arbitrary $n^{1+o(1)}$ overhead.
--
--   Give a complete, mathematically correct proof checked in Lean of the existence of one algorithm and fixed constants meeting both requirements on all input pairs, or of its logical negation. A negative answer must rule out every finite approximation constant, every fixed logarithmic exponent and every permitted randomized algorithm and word-size constant; failure at one chosen factor or for deterministic algorithms alone is insufficient. A conditional lower bound gives only a conditional conclusion unless its hypothesis is also proved. An $n^{1+\eta}$-time algorithm for a fixed positive $\eta$, an approximation factor growing with input length, an additive-error guarantee, an expected-time bound alone, or a theorem only for distant pairs does not settle the question. A large but fixed approximation constant is acceptable. This is an existence question, with no additional numerical approximation tolerance on its answer.
-- source:
--   TCS-6624, Constant-factor edit-distance approximation in \(O(n\operatorname{polylog} n)\) time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6624. Alexandr Andoni; Negev Shekel Nosatzki Edit Distance in Near-Linear Time: It’s a Constant Factor, SIAM Journal on Computing 55(4), pp. 708–786. Publisher abstract and history checked: accepted 31 March 2026, published online 17 August 2026. Full proof locators below use the accessible preprint, not the journal text. https://epubs.siam.org/doi/10.1137/21M1392322. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/WordStrings.lean (TCS500.Full.D.nearLinearEdit).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS6624 :
    TCS500.Full.D.nearLinearEdit := by sorry
