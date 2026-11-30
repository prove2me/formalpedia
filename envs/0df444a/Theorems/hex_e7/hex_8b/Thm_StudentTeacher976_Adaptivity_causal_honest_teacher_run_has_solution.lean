-- Prove2me | Theorems.hex_e7.hex_8b.Thm_StudentTeacher976_Adaptivity_causal_honest_teacher_run_has_solution
-- name    : StudentTeacher976.Adaptivity.causal_honest_teacher_run_has_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:48:22.453593+00:00
-- url     : https://prove2.me/theorems/e78b784a-c8e4-59ca-a934-6f2494b9173d
-- title:
--   A winning student reaches a valid answer along any legal honest causal run
-- statement:
--   Let $P$ be a refutable presentation of a relation $R$, and let a correctly shaped student $f$ win with round and query functions $r,q$. Let an unrestricted causal teacher receive the input, round, all preceding reply batches, and the current simultaneous candidate batch. Assume it returns one reply of the exact legal width for each candidate. Also assume that whenever any candidate passes the presentation's test against its corresponding reply, the current batch contains an actual $R$-answer.
--
--   Starting with $H_0=[]$, construct the causal run
--
--   $$H_{t+1}=H_t\mathbin{+\!+}[\operatorname{Teacher}(x,t,H_t,f(x,t,H_t))].$$
--
--   For every input $x$ this run contains a valid answer within the round budget:
--
--   $$\exists t<r(\max\{1,|x|\})\;\exists y\in f(x,t,H_t):R(x,y).$$
--
--   The theorem permits teachers that depend on the full past and current round. It requires no computability of the student or teacher and no polynomial-time resource premise; it is the finite semantic consequence of universal-history winning and the explicit reply contracts.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7, causal student interaction against unrestricted teachers and winning quantified over complete legal reply histories. Derived semantic run-completeness step underlying the simulation in Section3.1 pp20–21.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.causal_honest_teacher_run_has_solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hwidth : ∀ x t past C,(teacher x t past C).length=C.length ∧
      ∀ z∈teacher x t past C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x t past C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x t past C).getD j [])) →
      ∃ y∈C,R x y) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    ∃ t,t<resource r x.length ∧ ∃ y∈f x t (H t),R x y := by sorry
