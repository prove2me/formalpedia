-- Prove2me | Theorems.hex_dc.hex_8d.Thm_StudentTeacher976_Adaptivity_uniform_selector_from_preterminal_causal_teacher_on_domain
-- name    : StudentTeacher976.Adaptivity.uniform_selector_from_preterminal_causal_teacher_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:24:11.361311+00:00
-- url     : https://prove2.me/theorems/dc8dfc41-0312-5de5-a292-3d47e8d8fea8
-- title:
--   Uniform selector extraction needs teacher contracts only through first passage
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$. Fix polynomial-time round and query functions, a uniform shaped student that wins against every complete legal history, and a causal teacher with a uniform same-level oracle realizer. Let $D$ be any set of inputs, without a decidability requirement.
--
--   For each input in $D$, require the following contracts only at actual rounds where every earlier candidate–reply test failed:
--
--   1. There is one reply per current candidate, each of the presentation's exact refutation width.
--   2. Every current candidate passing its corresponding reply is a valid answer for $R$.
--
--   Then there is one globally clocked uniform selector correct on $D$:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}\;\forall x\in D,\qquad R(x,S(x)).$$
--
--   No legality or honesty law is required at rounds after the first passing round. The selector computes a stopped causal history and selects a passing candidate from its final round. Teacher efficiency remains an explicit premise, rather than a requirement on unrestricted teachers in the search-relation class.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 universal winning and uniform computation; Section3.1 pp20–21 ignoring already-won runs and Algorithm1 stopping at success. Derived domain-restricted oracle selector criterion with explicit efficient teacher and legality/honesty only through the first passing round.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_from_preterminal_causal_teacher_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      ∀ j,j<(f x t (H x t)).length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFP i S ∧ ∀ x∈domain,R x (S x) := by sorry
