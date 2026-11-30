-- Prove2me | Theorems.hex_f2.hex_09.Thm_StudentTeacher976_Adaptivity_good_pair_exists_without_uniformity
-- name    : StudentTeacher976.Adaptivity.good_pair_exists_without_uniformity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:12:11.683629+00:00
-- url     : https://prove2.me/theorems/f2092f27-0ed0-52d5-82b3-0224b5251271
-- title:
--   Claim3.1 at fixed parameters without student uniformity
-- statement:
--   Keep the complete operational setup of Claim3.1: a fixed witness presentation $W$ of a language $L$, admissible resource functions $r,q$, an input-word length $n$, and tuple width
--
--   $$
--   k=r(\max\{1,nk\}).
--   $$
--
--   Let $f$ be any tuple candidate function satisfying the prescribed shape conditions at these fixed parameters. Assume its operational normalization wins in $k$ rounds with the prescribed number of parallel queries against every legal full history. No computability hypothesis is imposed on $f$.
--
--   Let $V$ be a set of exactly $k$ positive $n$-bit instances. Then
--
--   $$
--   \exists x\in V\quad (V\setminus\{x\},x)\text{ is a good pair for }f.
--   $$
--
--   A good pair retains its full source meaning: in the actual execution on the ordered tuple with the fixed least-witness teacher, the teacher never provides the coordinate of $x$ with its witness. Neither a successful run nor a short teacher trace is included as an extra hypothesis.
--
--   This fixed-parameter generalization removes the uniform-program premise from the captain's completed Claim3.1 while preserving its normalization, universal-history winning and fixed-teacher conditions. It applies in particular to an advised student. The uniform surrogate used in its proof is used only for the combinatorial claim; the original student's program remains the one used in the advice construction.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20, Claim3.1 and its complete operational preamble. Strict fixed-parameter generalization removing only the student uniformity premise, proved by finite realization and reusing the completed canonical Claim3.1; the original source statement is not replaced.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.good_pair_exists_without_uniformity (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (V : Finset Word) (hV : ∀ x ∈ V, x ∈ positiveInputs W n) (hcard : V.card = k) :
    ∃ x ∈ V, GoodPair W n k (resource q (n * k)) f (V.erase x) x := by sorry
