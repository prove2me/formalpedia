-- Prove2me | Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
-- name    : StudentTeacher976.Adaptivity.clocked_oracle_language_in_next_level
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:07:43.207132+00:00
-- url     : https://prove2.me/theorems/fdc90c19-b078-576a-9c48-f81949ffc8d7
-- title:
--   Clocked $\Sigma_i^p$ oracle computation lies in $\Sigma_{i+1}^p$
-- statement:
--   Let $i\ge0$, let $O$ be the characteristic function of a language in $\Sigma_i^p$, let $M$ be a fixed finite-transition oracle machine, and fix a polynomial clock $p$. Its bounded acceptance language satisfies
--
--   $$
--   \{x:M^O(x)\text{ has accepted by time }p(|x|)\}\in\Sigma_{i+1}^p.
--   $$
--
--   The machine and polynomial are chosen before all input words. Inputs on which the deadline has expired without acceptance are rejected by this language, so no assumption that $M$ halts within the clock is needed. All hierarchy levels, the empty input, and zero clock values are included.
--
--   This operational form of the oracle-to-alternation inclusion provides the standard bridge from deterministic oracle predicates to bounded alternating witness presentations. It specializes the oracle-answer transcript argument in Arora–Barak §5.5 to deterministic machines and the published bounded-run interface.
-- source:
--   Sanjeev Arora and Boaz Barak, Computational Complexity: A Modern Approach, web draft 2007-01-08, Chapter 5, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.5 Theorem 5.15 and oracle-answer transcript proof, printed pp.98–99 (PDF pp.10–11). Deterministic bounded-time specialization, including the pure base level. Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7 and §3.1 p.19, hierarchy and witness-computation interfaces.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle

theorem StudentTeacher976.Adaptivity.clocked_oracle_language_in_next_level
    (i : ℕ) (O : Oracle) (hO : {q : Word | O q=true}∈StudentTeacher976.Adaptivity.Sigma i)
    (M : OTM) (p : Polynomial ℕ) :
    {x : Word | M.result O x (p.eval x.length)=some true}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
