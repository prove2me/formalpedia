-- Prove2me | Theorems.hex_e6.hex_5b.Thm_OpenProblems_QEDE156_claim
-- name    : OpenProblems.QEDE156.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:29.244555+00:00
-- url     : https://prove2.me/theorems/e65bc7a3-76fb-4cb6-84f4-3ecf23705c77
-- title:
--   Can additive squares be avoided over the integers?
-- statement:
--   Decide whether there exist a finite set $S\subset\mathbb{Z}$ and $w:\mathbb{N}\to S$ such that for all $i\ge0$ and $k\ge1$, $\sum_{j=i}^{i+k-1}w(j)\neq\sum_{j=i+k}^{i+2k-1}w(j)$. Equivalently, by compactness: is there a finite $S\subset\mathbb Z$ for which arbitrarily long finite words over $S$ avoid additive squares?
-- source:
--   QED open problem QED-E156, https://floration.github.io/QED/#QED-E156

import Mathlib
import Definitions.hex_35.hex_3b.Def_QED_E156

namespace OpenProblems.QEDE156
theorem claim : Claim := by sorry
end OpenProblems.QEDE156
