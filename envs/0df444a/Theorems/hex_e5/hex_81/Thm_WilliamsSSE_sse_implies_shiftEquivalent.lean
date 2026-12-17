-- Prove2me | Theorems.hex_e5.hex_81.Thm_WilliamsSSE_sse_implies_shiftEquivalent
-- name    : WilliamsSSE.sse_implies_shiftEquivalent
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T12:31:29.57213+00:00
-- url     : https://prove2.me/theorems/e5810cbb-c6e0-5e0d-8e1b-5e1c0610f7f7
-- title:
--   Strong shift equivalence implies shift equivalence
-- statement:
--   Let $A$ and $B$ be square nonnegative integer matrices of arbitrary finite orders $m,n$, including zero. If they are connected by a finite chain of elementary moves $RS\mapsto SR$ over the nonnegative integers, then
--
--   $$
--   \exists\ell\geq 1,\ R\in\mathbb N^{m\times n},\ S\in\mathbb N^{n\times m},\quad
--   AR=RB,\quad SA=BS,\quad RS=A^\ell,\quad SR=B^\ell.
--   $$
--
--   The hypothesis permits a chain of length zero. The conclusion still requires positive lag. It gives a necessary condition that can be tested separately from the existence of an elementary chain.
-- source:
--   K. H. Kim and F. W. Roush, The Williams conjecture is false for irreducible subshifts, Ann. of Math. 149 (1999), https://arxiv.org/pdf/math/9907095, §2, p. 547, implication for every coefficient semiring, specialized to nonnegative integers.

import Definitions.hex_1e.hex_86.Def_WilliamsSSE_Matrices

set_option autoImplicit false

namespace WilliamsSSE

theorem sse_implies_shiftEquivalent (A B : Square) (h : SSE A B) :
    ShiftEquivalent A B := by sorry

end WilliamsSSE
