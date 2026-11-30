-- Prove2me | Theorems.hex_e6.hex_b5.Thm_StudentTeacher976_Adaptivity_uniform_selector_from_reachable_causal_teacher_on_domain
-- name    : StudentTeacher976.Adaptivity.uniform_selector_from_reachable_causal_teacher_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:23:19.755785+00:00
-- url     : https://prove2.me/theorems/e6b56ba7-0468-581c-8da0-53ccc851c8fb
-- title:
--   A causal teacher honest on reachable inputs yields a uniform selector
-- statement:
--   Let $P$ be a refutable presentation of a search relation $R$ at hierarchy level $i$. Let $f$ be a uniform student of the prescribed shape that wins with polynomial-time round and query functions $r,q$. Fix an arbitrary set of inputs $D$. A causal teacher may depend on the input, round, full preceding history, and current simultaneous candidate batch. Suppose one globally polynomially clocked oracle program at level $i$ computes this teacher on these encoded arguments.
--
--   Form its actual history by
--
--   $$H_x(0)=[],\qquad H_x(t+1)=H_x(t)\mathbin{+\!+}[\theta(x,t,H_x(t),f(x,t,H_x(t)))].$$
--
--   For each input in $D$, assume only along these actual prefixes before the round budget that the teacher returns one reply per candidate, each of the presentation's exact refutation width. Also assume pointwise honesty on this run: if a candidate passes its corresponding actual reply, that same candidate satisfies $R$. Then there is one uniformly polynomially clocked level-$i$ oracle function $S$ such that
--
--   $$\forall x\in D,\quad R(x,S(x)).$$
--
--   No decision procedure for $D$ is needed, and the program has a global polynomial clock even outside $D$. Correctness is asserted only on $D$. This is a conditional simulation criterion: the efficient causal teacher and its actual-run contracts are explicit hypotheses, not consequences of faithfulness of a presentation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal simultaneous-query winning; Section3.1 pp20–21 actual teacher runs and their algorithmic simulation. Derived computational simulation criterion with explicit efficient-teacher, actual-prefix legality and pointwise honesty hypotheses; no generic teacher existence assertion.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_from_reachable_causal_teacher_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length → ∀ j,j<(f x t (H x t)).length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFP i S ∧ ∀ x∈domain,R x (S x) := by sorry
