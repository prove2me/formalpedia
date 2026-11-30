-- Prove2me | Theorems.hex_e2.hex_18.Thm_StudentTeacher976_Adaptivity_sigma_oracle_tagged_join
-- name    : StudentTeacher976.Adaptivity.sigma_oracle_tagged_join
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:37.559797+00:00
-- url     : https://prove2.me/theorems/e2186191-746b-5c25-92c8-d0a4b1334321
-- title:
--   Joining two fixed $\Sigma_i^p$ oracle languages preserves the level
-- statement:
--   Let $i\ge0$ and let $L_0,L_1\in\Sigma_i^p$ be binary-word languages. Define $J$ by examining the first bit of its input and applying the selected language to the tail. More explicitly,
--
--   $$
--   0x\in J\Longleftrightarrow x\in L_0,
--   \qquad
--   1x\in J\Longleftrightarrow x\in L_1,
--   \qquad
--   \epsilon\in J\Longleftrightarrow\epsilon\in L_0.
--   $$
--
--   Then
--
--   $$
--   J\in\Sigma_i^p.
--   $$
--
--   The zero-th hierarchy level and the empty input are included. A fixed tagged oracle therefore combines two fixed oracle languages without increasing their hierarchy level. This enables uniform computations that were initially described using different fixed $\Sigma_i^p$ oracles to use one oracle language.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.2 Definition5.4, printed p.93/PDF5: same-level alternating presentations, applied to a polynomial-time input-tag case distinction with common padded quantifier lengths. Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 and §3.1 Algorithm1 p.21: uniform fixed-oracle routines. Operational finite-join closure needed when composing these routines.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle

theorem StudentTeacher976.Adaptivity.sigma_oracle_tagged_join
    (i : ℕ) (L0 L1 : StudentTeacher976.Adaptivity.Language)
    (h0 : L0∈StudentTeacher976.Adaptivity.Sigma i)
    (h1 : L1∈StudentTeacher976.Adaptivity.Sigma i) :
    {w : Word | if w.headD false then w.tail∈L1 else w.tail∈L0}∈
      StudentTeacher976.Adaptivity.Sigma i := by sorry
