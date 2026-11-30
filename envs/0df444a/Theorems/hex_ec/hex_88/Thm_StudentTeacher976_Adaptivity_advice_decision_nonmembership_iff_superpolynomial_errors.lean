-- Prove2me | Theorems.hex_ec.hex_88.Thm_StudentTeacher976_Adaptivity_advice_decision_nonmembership_iff_superpolynomial_errors
-- name    : StudentTeacher976.Adaptivity.advice_decision_nonmembership_iff_superpolynomial_errors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:49:58.686313+00:00
-- url     : https://prove2.me/theorems/ec884efc-1b00-5aaa-946c-3069a1929791
-- title:
--   Advice nonmembership is equivalent to superpolynomial error counts
-- statement:
--   Fix a hierarchy level $i$ and any binary language $L$. For an advised original-level word computation $f$, let $E_f(n)$ be the set of $n$-bit inputs on which its first output bit, with default false, differs from membership in $L$. Then
--
--   $$L\notin\Delta_{i+1}^p/\mathrm{poly}
--   \quad\Longleftrightarrow\quad
--   \forall f\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\ \forall p\in\mathbb N[X]\ \forall N\in\mathbb N\
--   \exists n\ge\max(1,N):\ |E_f(n)|>p(n).$$
--
--   Thus every advised baseline has more than any prescribed polynomial number of errors at arbitrarily large lengths precisely when $L$ has no exact advised decision procedure. No hierarchy-membership assumption on $L$ is needed. This is an absolute error-count assertion, not a positive lower bound on the fraction of errors.
--
--   **Formalization Note.** The statement expresses the cardinality lower bound by a finite set $V\subseteq E_f(n)$ with $|V|>p(n)$, equivalent because the length-$n$ word space is finite.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 (decision hardness) and Section3.1 pp20–21 (finite residual reference table in polynomial advice). Derived quantitative characterization from polynomial-count error correction and the bound of 2^n binary words at length n.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.advice_decision_nonmembership_iff_superpolynomial_errors (i : ℕ) (L : Language) :
    L∉DeltaPoly i ↔
      ∀ f : Word → Word, AdviceComputations.InFPAdvice i f →
        ∀ (p : Polynomial ℕ) (N : ℕ), ∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧
          (∀ x∈V,x.length=n ∧ ¬(x∈L ↔ (f x).headD false=true)) ∧
          p.eval n<V.card := by sorry
