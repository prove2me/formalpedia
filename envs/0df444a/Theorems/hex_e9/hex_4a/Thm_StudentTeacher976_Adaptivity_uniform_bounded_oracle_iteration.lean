-- Prove2me | Theorems.hex_e9.hex_4a.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration
-- name    : StudentTeacher976.Adaptivity.uniform_bounded_oracle_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:23:30.956001+00:00
-- url     : https://prove2.me/theorems/e94a12ec-304d-5d14-83f7-f6613a127ab3
-- title:
--   Uniform polynomially bounded iteration in $\mathrm{FP}^{\Sigma_i^p}$
-- statement:
--   Fix a hierarchy level $i\ge0$ and a word function $f\in\mathrm{FP}^{\Sigma_i^p}$. Suppose a pure polynomial-time preparation routine maps each input word $x$ to an iteration count $t(x)$, encoded in unary, and an initial word $s_0(x)$. Let $B$ be one polynomial satisfying
--
--   $$
--   \forall x\;\forall j\le t(x),\qquad
--   |f^j(s_0(x))|\le B(|x|).
--   $$
--
--   Then the complete iteration has a uniform polynomial-time computation with one fixed $\Sigma_i^p$ oracle:
--
--   $$
--   x\longmapsto f^{t(x)}(s_0(x))
--   \quad\in\mathrm{FP}^{\Sigma_i^p}.
--   $$
--
--   One machine, oracle language, and polynomial clock work for all input words. The intermediate-size bound is an explicit hypothesis, and unary encoding of the iteration count makes its polynomial bound part of the preparation guarantee. Zero iterations and the empty input are included; no advice is used.
--
--   This is the computational closure needed for repeated oracle simulations and bounded witness-prefix search. It distinguishes bounded intermediate configurations from an uncontrolled number of increasingly large oracle computations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 uniform oracle students; §3.1 Algorithm1 p.21, polynomially bounded student/teacher simulation; AppendixA pp.39–40 uniform conversion. Standard polynomial-substitution argument for the oracle-machine model: Gottesman, CMSC858L Spring2023 Lecture9, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 Definition3 and substitution proof p.4. The explicit orbit and unary-count hypotheses are the operational bounded-iteration form of that argument.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.uniform_bounded_oracle_iteration
    (i : ℕ) (f : Word → Word) (hf : InFP i f)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ)
    (horbit : ∀ x : Word,∀ j≤(prep x).1,(f^[j] (prep x).2).length≤B.eval x.length) :
    InFP i (fun x => f^[(prep x).1] (prep x).2) := by sorry
