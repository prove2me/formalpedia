-- Prove2me | Theorems.hex_eb.hex_53.Thm_StudentTeacher976_Adaptivity_positive_fixed_teacher_short_traces_give_advice
-- name    : StudentTeacher976.Adaptivity.positive_fixed_teacher_short_traces_give_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:22:04.031166+00:00
-- url     : https://prove2.me/theorems/eb53d3c0-3728-5aab-b229-080be387a997
-- title:
--   Short fixed-teacher runs on positive sets suffice for advised decision
-- statement:
--   Let $W$ be a bounded witness presentation of a language $L$ at hierarchy level $i$. Let $r,q$ be admissible round and query functions, and let one fixed polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize the tuple student $f$ on every input and history.
--
--   For every $n,k>0$ satisfying the exact resource equation $k=r(nk)$, require the prescribed tuple-student shape. Require only the following stopping condition: for every $k$-element set $V$ of positive words of length $n$, the actual fixed least-witness teacher execution on its sorted tuple satisfies
--
--   $$
--   \bigl|\operatorname{Trace}_W(f,q(nk),\operatorname{sort}(V);k)\bigr|<k.
--   $$
--
--   Assume polynomially bounded exact fixed points: for one constant $d$ and every $n>0$, some $k$ satisfies
--
--   $$
--   1\le k\le(n+1)^d,\qquad k=r(nk).
--   $$
--
--   Then
--
--   $$
--   L\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   The actual execution uses the published normalization and fixed least-witness teacher. No universal winning condition, success on mixed positive/negative tuples, or success for arbitrary reply histories is assumed. The uniform advised program, source shape, positive sorted input sets, and exact raw resource values are explicit. This form isolates the execution-specific premise needed by the source advice construction.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.19–21, Claim3.1, counting good pairs and Algorithm1 advice simulation; AppendixA pp.39–40, exact size conversion. Derived execution-specific refinement: the advice construction needs only short fixed-teacher runs on positive sorted k-sets.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.positive_fixed_teacher_short_traces_give_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by sorry
