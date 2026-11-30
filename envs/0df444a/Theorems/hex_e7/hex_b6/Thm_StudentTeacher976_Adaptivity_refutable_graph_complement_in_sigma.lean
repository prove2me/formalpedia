-- Prove2me | Theorems.hex_e7.hex_b6.Thm_StudentTeacher976_Adaptivity_refutable_graph_complement_in_sigma
-- name    : StudentTeacher976.Adaptivity.refutable_graph_complement_in_sigma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:06:27.235544+00:00
-- url     : https://prove2.me/theorems/e7b6edcc-b4d2-5780-a88e-48ca4063308d
-- title:
--   The complement graph of a refutable relation lies in the next Sigma level
-- statement:
--   Let $i\ge0$, let $R$ be a binary-word search relation, and let $P$ be a faithful refutable presentation at level $i$. Write $\varphi_P$ for its deterministic $\Sigma_i^p$-oracle test and $b_P$ for its exact refutation-length polynomial. Let
--
--   $$
--   G_R=\{\langle x,y\rangle:\ R(x,y)\}
--   $$
--
--   be the canonically encoded relation graph. Then
--
--   $$
--   G_R^{\mathrm c}\in\Sigma_{i+1}^p.
--   $$
--
--   The complement is taken in the whole binary-word space. In particular it contains malformed pair encodings. On a canonical pair, nonmembership is witnessed by an actual counterexample of width $b_P(|x|)$. The normal-form construction pads this to a polynomial in the encoded pair's length and recovers the original counterexample by taking its prescribed prefix. Empty inputs and zero certificate widths are included.
--
--   This is the graph-complexity consequence of Definition1.1 used when moving from a faithful refutation predicate to an ordinary hierarchy language. A single query to a next-level Sigma oracle can consequently decide the graph. It supplies no original-level decision procedure or presentation translator.
--
--   **Formalization Note.** Encoding and padding here concern the internal graph-verifier input. They do not change the raw input length used to evaluate any Student–Teacher budget.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Definition1.1 p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Direct normal-form consequence: nonmembership in the relation graph is a bounded existential refutation. The native proof uses the mission’s Proved bounded-oracle acceptance and initial existential-block closure interfaces; standard hierarchy source: Arora–Barak, Computational Complexity: A Modern Approach, Chapter5 Definition5.4 printedp.93/PDFp.5 and Theorem5.15 printedpp.98–99/PDFpp.10–11, https://theory.cs.princeton.edu/complexity/phchap.pdf.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.refutable_graph_complement_in_sigma (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
