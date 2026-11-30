-- Prove2me | Theorems.hex_f7.hex_e0.Thm_OpenProblems_QEDE150_claim
-- name    : OpenProblems.QEDE150.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:40.886516+00:00
-- url     : https://prove2.me/theorems/f7e0d12f-df79-574f-a607-92dfdf0aa32e
-- title:
--   Beat n^2 empty triangles
-- statement:
--   For a finite $S\subset\mathbb{R}^2$ with no three points collinear, let $e(S)$ be the number of 3-subsets $T\subseteq S$ with $\operatorname{conv}(T)\cap S=T$. Let $h_3(n)=\min_{|S|=n}e(S)$. Prove that there is $c>0$ with $h_3(n)\ge(1+c)\,n^2$ for all sufficiently large $n$. (Known: $n^2-\tfrac{32}{7}n+\tfrac{22}{7}\le h_3(n)\le(1.6195\ldots+o(1))\,n^2$.)
-- source:
--   QED open problem QED-E150, https://floration.github.io/QED/#QED-E150

import Mathlib
import Definitions.hex_49.hex_b2.Def_QED_E150

namespace OpenProblems.QEDE150
theorem claim : Claim := by sorry
end OpenProblems.QEDE150
