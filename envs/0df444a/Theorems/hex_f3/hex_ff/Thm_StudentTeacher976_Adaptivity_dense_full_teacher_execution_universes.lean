-- Prove2me | Theorems.hex_f3.hex_ff.Thm_StudentTeacher976_Adaptivity_dense_full_teacher_execution_universes
-- name    : StudentTeacher976.Adaptivity.dense_full_teacher_execution_universes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:16:36.973129+00:00
-- url     : https://prove2.me/theorems/f3ff6b79-791b-584f-999d-0f6beab724bf
-- title:
--   Hard languages have dense universes of full teacher runs
-- statement:
--   Assume
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There is one language $L\in\Sigma_{i+1}^p$ with witness presentation $W$, chosen before all following parameters. Choose any positive polynomially bounded width function $\kappa$, any admissible parallel query budget $q$, and an advised uniform tuple student shaped at those widths and raw sizes $n\kappa(n)$. Choose any positive polynomially bounded denominator $\sigma(n)$, any polynomially bounded threshold $b(n)\ge\kappa(n)-1$, and exceptional lists $E_n$ of polynomially bounded cardinality.
--
--   At arbitrarily large positive lengths $n$, there is a positive $n$-bit universe $V$ avoiding $E_n$ and larger than $b(n)$ such that, writing $F_V$ for its $\kappa(n)$-element subsets whose actual fixed-teacher trace has full length $\kappa(n)$,
--
--   $$\bigl(\sigma(n)-1\bigr)\binom{|V|}{\kappa(n)}<\sigma(n)|F_V|.$$
--
--   Thus the fraction of full-length runs is greater than $1-1/\sigma(n)$. The result concerns actual canonical teacher runs and requires student shape and uniform advised computation, with no winning hypothesis. Width sequences need only be polynomially bounded, so every polynomial exact source size-conversion sequence is included.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, hard-language selection, omitted-coordinate incidence counting and polynomial-advice contradiction. Quantitative density strengthening using total actual trace deficits and the generalized polynomial-advice criterion; applies outside count-bounded exceptional vertex lists.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.dense_full_teacher_execution_universes (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (σ b : ℕ → ℕ) (p B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n) →
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (V : Finset Word),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ V, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < V.card ∧
        (σ n-1)*V.card.choose (κ n) < σ n *
          ((V.powersetCard (κ n)).filter fun T =>
            (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n).card := by sorry
