-- Prove2me | Theorems.hex_fc.hex_7a.Thm_StudentTeacher976_Adaptivity_oracle_answer_certificate
-- name    : StudentTeacher976.Adaptivity.oracle_answer_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:22.544139+00:00
-- url     : https://prove2.me/theorems/fc7a614a-eb88-587f-a4ed-b4e06a55126f
-- title:
--   Positive and negative oracle answers have aligned alternating certificates
-- statement:
--   Let $\ell$ be a list of word lengths, let $V$ be an arbitrary predicate on word lists, and let $a\in\{0,1\}$ be a proposed answer to the existential-first alternating statement $A_1(\ell;V)$.
--
--   The answer is correct exactly when one of the following aligned certificates holds:
--
--   $$
--   \bigl(A_1(\ell;V)\Longleftrightarrow a=1\bigr)
--   \quad\Longleftrightarrow\quad
--   \begin{cases}
--   A_1(\ell\frown[0];\ Y\mapsto V(\operatorname{take}_{|\ell|}Y)), & a=1,\\
--   A_1(0::\ell;\ Y\mapsto\neg V(\operatorname{tail}Y)), & a=0.
--   \end{cases}
--   $$
--
--   In the first line, $\ell\frown[0]$ denotes appending a single zero-length block to the list $\ell$. Both cases start existentially and have exactly $|\ell|+1$ blocks. Empty lists and zero-length original blocks are included.
--
--   The positive case ignores a final dummy block. The negative case dualizes the original alternating formula and inserts an initial dummy existential block. This alignment allows all proposed oracle responses, regardless of their Boolean values, to be checked in common alternating blocks.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.5 Theorem5.15 proof, printed pp.98–99/PDF10–11, existential certificates for positive oracle responses and universal certificates for negative responses; §5.2 Definition5.4 printed93/PDF5. Exact zero-block alignment used in the all-level oracle-to-alternation formalization for Ježil–Tsintsilidas, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp.6–7 and §3.1 computation interfaces.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle

theorem StudentTeacher976.Adaptivity.oracle_answer_certificate (ms : List ℕ) (answer : Bool) (V : List Word → Prop) :
    (AvgPHETH.AltLen ms true V ↔ answer=true) ↔
      (if answer then AvgPHETH.AltLen (ms++[0]) true (fun ys => V (ys.take ms.length))
       else AvgPHETH.AltLen (0::ms) true (fun ys => ¬V ys.tail)) := by sorry
