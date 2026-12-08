-- Prove2me | Theorems.hex_fd.hex_4f.Thm_TCS500_Atlas_TCS7388
-- name    : TCS500.Atlas.TCS7388
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:40.627483+00:00
-- url     : https://prove2.me/theorems/fd4f208b-0f4b-5ea4-b96e-1dc70f593815
-- title:
--   Average-case optimality of standard Shellsort (TCS-7388)
-- statement:
--   Does there exist a choice, for every $n\ge2$, of a finite deterministic increment list $h^{(n)}=(h_1,\ldots,h_p)$, with $1\le h_i<n$ and $h_p=1$, such that standard Shellsort with these increments uses at most $Cn\log n$ key comparisons on average over a uniformly random permutation of $[n]$, for one absolute constant $C$? The list may depend on $n$ but not on the input permutation.
--
--   The array has positions $0,\ldots,n-1$ and contains distinct keys of ranks $1,\ldots,n$. At a pass with increment $h$, split positions into residue classes modulo $h$. In each residue class, process entries from left to right by ordinary insertion sort: compare the key being inserted with preceding keys, shift larger keys one position right in that subsequence, and stop at the first preceding key no larger than it or at the beginning. Count every actual comparison between two keys, including the final unsuccessful comparison when it occurs. Index and loop-bound tests are not key comparisons.
--
--   Passes execute in the prescribed order. The terminal increment one guarantees sorting for every input. The definition permits any fixed list of valid increments, not an input-dependent choice or randomized compare-exchange pattern. No monotone-decreasing restriction is silently added to the imported question. A sequence with redundant passes still pays for all their comparisons.
--
--   Let $C(h,\pi)$ be the total number of key comparisons on permutation $\pi$. The requested bound is $n!^{-1}\sum_{\pi\in S_n}C(h^{(n)},\pi)\le Cn\log n$ for all sufficiently large $n$; changing the logarithm base changes only the constant. This is a comparison-count existence question, with increments prescribed independently for each size. It imposes no separate bound on computing or describing those increments, and does not claim an overall RAM-time bound that includes generating them.
--
--   The input distribution is uniform over all rank permutations, not a random gap list or independent continuous key magnitudes with ties. Average-case success here is a bound on work: standard Shellsort still sorts every permutation exactly.
--
--   Give a complete Lean-checked proof that such a family of increment lists exists and has the stated uniform expectation bound, or a complete Lean-checked proof of its negation. A randomized modification of Shellsort, a bound on a restricted input distribution, or empirical comparison counts do not settle this deterministic-increment question. A lower bound for a single proposed sequence does not exclude all families.
-- source:
--   TCS-7388, Average-case optimality of standard Shellsort, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7388. Michael T. Goodrich Randomized Shellsort: A Simple Data-Oblivious Sorting Algorithm, JACM 58(6), article 27; §1 traditional algorithm and abstract on the randomized variant. https://ics.uci.edu/~goodrich/pubs/J-75.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Games.lean (Atlas500.GroupC.TCS7388).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS7388 :
    Atlas500.GroupC.TCS7388 := by sorry
