-- Prove2me | Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
-- name    : StudentTeacher976.Adaptivity.delta_decision_iff_uniform_boolean_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:33:52.116134+00:00
-- url     : https://prove2.me/theorems/e249815b-6c1b-5d82-8768-edec1ccfb6b7
-- title:
--   Operational deterministic oracle decisions are exactly uniform first-bit functions
-- statement:
--   At every hierarchy level $i$, an operational deterministic oracle language decider is equivalent to a uniform oracle word function whose first bit decides the language:
--
--   $$L\in\Delta_{i+1}^p\quad\Longleftrightarrow\quad
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\ \forall x,\quad
--   x\in L\iff\operatorname{head}(F(x),\mathrm{false})=\mathrm{true}.$$
--
--   The oracle and finite program are fixed before all inputs, with a global polynomial clock and halting on every word. Empty word output has decision bit false. This uniform equivalence supplies the underlying conversion for the polynomial-advice language/function interface.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 Delta and FP oracle conventions, Definitions1.1–1.2 verifiers/students, and Section3.1 pp20–21 decision simulation. Supporting operational conversion using actual polynomial-clock programs.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.delta_decision_iff_uniform_boolean_function (i : ℕ) (L : Language) :
     L ∈ Delta i ↔ ∃ F : Word → Word, InFP i F ∧ ∀ x, x∈L ↔ (F x).headD false=true := by sorry
