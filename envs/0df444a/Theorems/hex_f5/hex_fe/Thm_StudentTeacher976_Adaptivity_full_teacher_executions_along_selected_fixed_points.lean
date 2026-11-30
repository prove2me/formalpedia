-- Prove2me | Theorems.hex_f5.hex_fe.Thm_StudentTeacher976_Adaptivity_full_teacher_executions_along_selected_fixed_points
-- name    : StudentTeacher976.Adaptivity.full_teacher_executions_along_selected_fixed_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:42:23.929007+00:00
-- url     : https://prove2.me/theorems/f5fe5a9a-b630-51c1-ab2b-cba9a6174386
-- title:
--   Full fixed-teacher executions along every selected exact size sequence
-- statement:
--   Assume $\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}$ and fix an admissible round function $r$. There is a language $L\in\Sigma_{i+1}^p$ with bounded witness presentation $W$ satisfying the following assertion.
--
--   Choose any function $\kappa$ and constant $d$ for which, at every positive length,
--
--   $$
--   1\le\kappa(n)\le(n+1)^d,\qquad\kappa(n)=r(n\kappa(n)).
--   $$
--
--   Choose an admissible query function $q$ and a tuple student $f$ realized by one polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program. Require the source shape only at the selected sizes $(n,\kappa(n),q(n\kappa(n)))$. For any exceptional lists $B_n$ of polynomially bounded count and any threshold $N$, there exist $n>0$, $n\ge N$, and a $\kappa(n)$-element set $V$ of positive $n$-bit inputs avoiding $B_n$ such that
--
--   $$
--   \bigl|\operatorname{Trace}_W(f,q(n\kappa(n)),\operatorname{sort}(V);\kappa(n))\bigr|=\kappa(n).
--   $$
--
--   The language and witness presentation are chosen before the size sequence, query function, student, and exceptional lists. Neither the size sequence nor the exceptional lists need be computable. No shape condition is imposed at other widths, and no winning premise is imposed on the student. This is a selected-size robustness form of the source fixed-teacher obstruction.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, choice of p(n), fixed teacher and length-by-length advice contradiction; AppendixA pp39–40, exact polynomial fixed-point sizes. Derived selected-size robustness strengthening using the same source advice construction.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.full_teacher_executions_along_selected_fixed_points (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(κ : ℕ→ℕ)(d : ℕ),
      (∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n)) →
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀(B : ℕ→List Word)(p : Polynomial ℕ),(∀n,(B n).length≤p.eval n) →
      ∀N : ℕ,∃(n : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ (∀a∈V,a∈positiveInputs W n ∧ a∉B n) ∧ V.card=κ n ∧
        (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n := by sorry
