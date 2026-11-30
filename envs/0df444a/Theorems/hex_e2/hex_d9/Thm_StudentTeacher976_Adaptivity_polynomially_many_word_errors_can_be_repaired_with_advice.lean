-- Prove2me | Theorems.hex_e2.hex_d9.Thm_StudentTeacher976_Adaptivity_polynomially_many_word_errors_can_be_repaired_with_advice
-- name    : StudentTeacher976.Adaptivity.polynomially_many_word_errors_can_be_repaired_with_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:44:46.487749+00:00
-- url     : https://prove2.me/theorems/e2d9a7b6-e5de-5afd-98ec-77c05cb62375
-- title:
--   Polynomially many bounded word outputs can be corrected with advice
-- statement:
--   Let $f,g$ be word-valued functions, and suppose $f$ is computed by a polynomially clocked level-$i$ oracle program with polynomial advice. Suppose $g$ has polynomially bounded output length. For each length $n$, let $C_n$ be an arbitrary list of at most $c(n)$ words for some polynomial $c$. Assume $g$ agrees with $f$ away from this exception cover:
--
--   $$x\notin C_{|x|}\Longrightarrow g(x)=f(x).$$
--
--   Then
--
--   $$g\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   Neither the exception lists nor the corrected values need be computable. Advice may store polynomially many bounded replacement values for each length, but it must be fixed before all inputs of that length. This word-valued repair principle applies to witness outputs as well as decision bits; it does not allow an unbounded number or unbounded length of corrections.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p21 Algorithm1 polynomial advice storing Q and its witness values; AppendixA pp39–40 treatment of finite exceptional sizes. Derived word-valued advice-table repair principle, generalizing the decision-bit exceptional-input repair used in the formalization.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.polynomially_many_word_errors_can_be_repaired_with_advice (i : ℕ) (f g : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c b : Polynomial ℕ)
    (hcount : ∀ n,(C n).length≤c.eval n)
    (hbound : ∀ x,(g x).length≤b.eval x.length)
    (hcorrect : ∀ x,x∉C x.length → g x=f x) : InFPAdvice i g := by sorry
