-- Prove2me | Theorems.hex_e7.hex_b9.Thm_StudentTeacher976_Adaptivity_uniform_oracle_finite_word_update
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_finite_word_update
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:41:24.368337+00:00
-- url     : https://prove2.me/theorems/e7b9ec60-438e-5d5f-9f23-e4a40ae374de
-- title:
--   Uniform oracle computation is closed under fixed finite word updates
-- statement:
--   Let $f$ be a word function computed by a polynomially clocked level-$i$ oracle machine. Let $S$ be a fixed finite set of words and $g$ any word function. Replace the outputs of $f$ on $S$ by the corresponding values of $g$:
--
--   $$h(x)=\begin{cases}g(x),&x\in S,\\f(x),&x\notin S.\end{cases}$$
--
--   Then $h\in\mathrm{FP}^{\Sigma_i^p}$. No computability or global output bound is required for $g$: only its finitely many values on the fixed set are embedded in the replacement machine. The set and replacement values are chosen before all inputs. This is uniform finite-exception repair, as needed when extending constructions from sufficiently large input lengths to all inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA pp39–40 large-size conversion, together with Definition1.2 p7 all-input uniform students. Derived finite small-input replacement principle implementing the finite-exception step of the size-conversion formalization.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_finite_word_update (i : ℕ) (f g : Word → Word) (hf : InFP i f) (S : Finset Word) :
    InFP i (fun x => if x∈S then g x else f x) := by sorry
