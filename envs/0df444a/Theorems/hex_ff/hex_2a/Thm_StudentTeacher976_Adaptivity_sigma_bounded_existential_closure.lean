-- Prove2me | Theorems.hex_ff.hex_2a.Thm_StudentTeacher976_Adaptivity_sigma_bounded_existential_closure
-- name    : StudentTeacher976.Adaptivity.sigma_bounded_existential_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:12.147329+00:00
-- url     : https://prove2.me/theorems/ff2aa0c2-3397-55c6-b8de-e75cf5a4add1
-- title:
--   Bounded existential closure of $\Sigma_{i+1}^p$
-- statement:
--   Let $i\ge0$, let $L\in\Sigma_{i+1}^p$ be a language of binary words, and let $b$ be a polynomial with nonnegative integer coefficients. Using the fixed self-delimiting encoding of pairs, the bounded existential projection satisfies
--
--   $$
--   \{x:\exists y\in\{0,1\}^{b(|x|)}\;\langle x,y\rangle\in L\}
--   \in\Sigma_{i+1}^p.
--   $$
--
--   The polynomial is fixed before all inputs. Quantified witnesses have exactly the indicated length; zero witness lengths and empty inputs are included. The raw input length remains $|x|$, and the larger encoded pair length is accounted for explicitly.
--
--   This closure property is used when forming a witness language from an oracle-decidable graph and when merging an additional bounded search into an existing existential-first alternating predicate.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, web draft 2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.2 Definition 5.4, printed p.93 (PDF p.5): existential-first polynomial hierarchy presentations. Exact-length bounded-projection consequence by merging the two initial existential blocks. Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p.19 witness presentation and language construction.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle

theorem StudentTeacher976.Adaptivity.sigma_bounded_existential_closure
    (i : ℕ) (L : StudentTeacher976.Adaptivity.Language)
    (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1)) (b : Polynomial ℕ) :
    {x : Word | ∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L}∈
      StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
