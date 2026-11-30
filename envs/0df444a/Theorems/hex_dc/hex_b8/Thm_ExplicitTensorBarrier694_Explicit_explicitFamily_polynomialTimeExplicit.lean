-- Prove2me | Theorems.hex_dc.hex_b8.Thm_ExplicitTensorBarrier694_Explicit_explicitFamily_polynomialTimeExplicit
-- name    : ExplicitTensorBarrier694.Explicit.explicitFamily_polynomialTimeExplicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:02.409723+00:00
-- url     : https://prove2.me/theorems/dcb8fab8-0e1a-48a8-9bc5-89f64abcb92a
-- title:
--   The padded block tensors form a polynomial-time explicit family
-- statement:
--   Let $T_n\in\mathbb Z^{n\times n\times n}$ be the explicit family of Theorem 3.5 of the source: for $n\ge16$ put $e=\lfloor n^{1/4}\rfloor$, $m=\lfloor n/e^2\rfloor$ and let $T_n$ be $T_{e,m}$ zero-padded to size $n$; for $n<16$ let $T_n=0$. Then the family $(T_n)$ is polynomial-time explicit: there is a single deterministic one-tape Turing machine with a fixed finite alphabet which, given $n$ in binary, halts after at most $C(n+1)^d$ steps (constants $C,d$ independent of $n$) with all $n^3$ entries of $T_n$ written in binary (sign, binary digits, delimiter, in lexicographic order) starting at the head position.
--
--   The source justifies explicitness by observing that every nonzero entry is of the form $2^r$ with $r=n^{O(1)}$, so the whole output has polynomial length and is easy to produce.
--
--   **Formalization Note** `PolynomialTimeExplicit` uses Mathlib's `Turing.TM0` machines over the 8-letter alphabet `Fin 8`, the input `binary n`, and requires the tape right of the head at halting to be exactly `tensorWord (explicitFamily n)`.
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, p.2 (definition of polynomial-time explicit after Theorem 1.1) and p.3 (construction is polynomial-time explicit since entries are 2^r with r=n^{O(1)}), Theorem 3.5 p.11, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_60.hex_cc.Def_ExplicitTensorBarrier694_Explicit_Explicitness

namespace ExplicitTensorBarrier694.Explicit

theorem explicitFamily_polynomialTimeExplicit : PolynomialTimeExplicit explicitFamily := by sorry

end ExplicitTensorBarrier694.Explicit
