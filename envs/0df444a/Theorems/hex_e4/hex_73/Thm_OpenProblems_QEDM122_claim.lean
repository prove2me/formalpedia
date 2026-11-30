-- Prove2me | Theorems.hex_e4.hex_73.Thm_OpenProblems_QEDM122_claim
-- name    : OpenProblems.QEDM122.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:35.789346+00:00
-- url     : https://prove2.me/theorems/e4735395-61ad-5386-a752-63e08b13df4f
-- title:
--   The widest hollow body in 3-space
-- statement:
--   For a convex body (compact, convex, nonempty interior) $K\subset\mathbb{R}^3$ and $u\in\mathbb{Z}^3\setminus\{0\}$ let $w_u(K)=\max_{x\in K}\langle u,x\rangle-\min_{x\in K}\langle u,x\rangle$ and $w(K)=\min_{u\neq0}w_u(K)$. Call $K$ hollow if $\operatorname{int}K\cap\mathbb{Z}^3=\emptyset$. Prove or disprove: every hollow convex body $K\subset\mathbb{R}^3$ satisfies $w(K)\le 2+\sqrt2$. (Equivalently $\mathrm{Flt}(3)=2+\sqrt2$; known: $2+\sqrt2\le\mathrm{Flt}(3)<3.972$.)
-- source:
--   QED open problem QED-M122, https://floration.github.io/QED/#QED-M122

import Mathlib
import Definitions.hex_1e.hex_cb.Def_QED_M122

namespace OpenProblems.QEDM122
theorem claim : Claim := by sorry
end OpenProblems.QEDM122
