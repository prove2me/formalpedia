-- Prove2me | Theorems.hex_9c.hex_fc.Thm_ProofsInTheBook_Chapter36_chapter36
-- name    : ProofsInTheBook.Chapter36.chapter36
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-09-12T16:40:59.821856+00:00
-- url     : https://prove2.me/theorems/9cfc3924-b24f-4e50-b98f-b3ec9df262a2
-- title:
--   The combinatorial art-gallery guard bound
-- statement:
--   Let $n\in\mathbb N$, and let $S$ be a finite set of abstract triangles, each an ordered triple of distinct vertices in $\operatorname{Fin}(n)$. Assume `TriangulatedPolygon n S`: one starts with a single triangle and repeatedly adds a triangle sharing an existing edge, with its third vertex absent from every earlier triangle. There exists a set $G\subseteq\operatorname{Fin}(n)$ such that
--   $$|G|\le\lfloor n/3\rfloor,\qquad\forall T\in S,\quad G\cap\{T.a,T.b,T.c\}\ne\varnothing.$$
--   The ambient index set may contain unused vertices.
--
--   This is a finite combinatorial hitting-set bound. It does not assert geometric visibility or the existence of a triangulation for an arbitrary simple plane polygon.
-- source:
--   Martin Aigner and Günter M. Ziegler, Proofs from THE BOOK, 6th edition, Springer, 2018, Chapter 40, “How to guard a museum”, pp. 281–284 (https://doi.org/10.1007/978-3-662-57265-8_40). Formalization: https://github.com/xiangyazi24/proof_in_the_book/blob/88d88d141768cded75e782c525ef1bf04b8fe220/ProofsInTheBook/Chapter36.lean#L354. The book citation identifies the topic; the selected declaration has only the scope stated above.

import Mathlib
import Definitions.hex_00.hex_a5.Def_ProofsInTheBook_Chapter36
open ProofsInTheBook.Chapter36
open GuardColor

theorem ProofsInTheBook.Chapter36.chapter36 {n : ℕ} {S : Finset (AbsTriangle n)}
    (h : TriangulatedPolygon n S) :
    ∃ guards : Finset (Fin n), guards.card ≤ n / 3 ∧
      ∀ T ∈ S, ∃ v ∈ guards,
        v ∈ ({T.a, T.b, T.c} : Finset (Fin n)) := by sorry
