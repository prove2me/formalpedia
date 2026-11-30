-- Prove2me | Theorems.hex_e0.hex_92.Thm_OpenProblems_QEDE178_claim
-- name    : OpenProblems.QEDE178.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:43.96715+00:00
-- url     : https://prove2.me/theorems/e092b2e8-d740-40ec-8246-65512a7fa8ce
-- title:
--   Median selection in 2.5n comparisons
-- statement:
--   A comparison tree on $n$ elements has internal nodes labelled by pairs $(i,j)\in[n]^2$ (branch on $x_i<x_j$) and leaves labelled by an index in $[n]$; it computes the median if for every injective $x:[n]\to\mathbb N$ with $n$ odd the leaf reached outputs the $i$ with $|\{j:x_j<x_i\}|=(n-1)/2$. Let $V(n)$ be the minimum depth of such a tree. Claim: $V(n)\le (5/2+o(1))\,n$, i.e. $\forall\varepsilon>0\ \exists N\ \forall$ odd $n\ge N$: $V(n)\le(2.5+\varepsilon)n$.
-- source:
--   QED open problem QED-E178, https://floration.github.io/QED/#QED-E178

import Mathlib
import Definitions.hex_45.hex_da.Def_QED_E178

namespace OpenProblems.QEDE178
theorem claim : Claim := by sorry
end OpenProblems.QEDE178
