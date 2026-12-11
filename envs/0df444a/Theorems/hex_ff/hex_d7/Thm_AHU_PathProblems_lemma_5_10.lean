-- Prove2me | Theorems.hex_ff.hex_d7.Thm_AHU_PathProblems_lemma_5_10
-- name    : AHU.PathProblems.lemma_5_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:09.749704+00:00
-- url     : https://prove2.me/theorems/ffd7cc69-6688-589e-9dfb-9bd4c2395185
-- title:
--   Lemma 5.10 — $n\times n$ matrices over a closed semiring form a closed semiring
-- statement:
--   Let $(S,+,\cdot,0,1)$ be a closed semiring and $M_n$ the set of $n\times n$ matrices over $S$, with matrix addition $+_n$, matrix multiplication $\cdot_n$, the zero matrix $0_n$ and the identity $I_n$. Then $(M_n,+_n,\cdot_n,0_n,I_n)$ is a closed semiring, with countable sums of matrices taken entrywise. This holds for every $n\ge0$.
--
--   Differences from the source:
--   - encoding: closed semiring (S, +, ·, 0, 1) with properties 1–5; countable sums of sequences a₁ + a₂ + ⋯ → Mathlib Semiring S with a countable-sum operation csum over countable index types and IsClosedSemiring (idempotent +, finite sums agree, reindexing along surjections, block associativity, two-sided distributivity over csum); reason: properties 1–3 are Semiring plus idempotence; a sum over a countable type is a sum of a sequence after reindexing, so the fields are exactly properties 4–5
--   - reading: (M_n, +_n, ·_n, 0_n, I_n) is a closed semiring (the infinite sum on M_n is not specified) → IsClosedSemiring for the entrywise countable sum on Matrix (Fin n) (Fin n) S; reason: in a closed semiring the countable sum is the least upper bound for a ≤ b ⟺ a + b = b, which in M_n is entrywise, so the entrywise sum is the only one possible
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 5.10, p. 202

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_e1.hex_be.Def_AHU_PathProblems_MatrixCSum

namespace AHU.PathProblems

universe u

/-- **Lemma 5.10 (AHU 1974, p. 202).** Let `(S, +, ·, 0, 1)` be a closed semiring and `M_n` the
set of `n × n` matrices over `S`, with matrix addition `+_n`, matrix multiplication `·_n`, the
zero matrix `0_n` and the identity matrix `I_n`. Then `(M_n, +_n, ·_n, 0_n, I_n)` is a closed
semiring, countable sums of matrices being taken entrywise. -/
theorem lemma_5_10 {S : Type u} [Semiring S] [CountableSum S] (hS : IsClosedSemiring S)
    (n : ℕ) : IsClosedSemiring (Matrix (Fin n) (Fin n) S) := by sorry

end AHU.PathProblems
