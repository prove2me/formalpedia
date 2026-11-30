-- Prove2me | Theorems.hex_ed.hex_bb.Thm_StudentTeacher976_Adaptivity_advised_causal_teachers_have_superpolynomial_contract_failures
-- name    : StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_contract_failures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:58:50.247158+00:00
-- url     : https://prove2.me/theorems/edbb04f3-d2d5-5157-bfb7-ef20bdbf4c46
-- title:
--   Efficient causal teachers for selector-hard search have superpolynomial contract failures
-- statement:
--   Let $P$ be a refutable presentation of a total search relation $R$ at hierarchy level $i$, and assume $R$ has no selector computable at level $i$ with polynomial advice. Fix polynomial-time round and query functions, and an advised student of the prescribed shape that wins against every complete legal history. Let a causal teacher, seeing the input, round, full preceding history and current batch, have an advised oracle realizer.
--
--   Call an input good for this actual student-teacher run if both conditions hold throughout the round budget: the teacher returns one exact-width reply per actual candidate, and every actual candidate passing its corresponding reply is itself a valid answer for $R$.
--
--   For every polynomial $p$ and length threshold $N$, there is a positive length $n\ge N$ and a finite set $V$ of distinct $n$-bit inputs such that
--
--   $$|V|>p(n),\qquad\forall x\in V,\quad x\text{ is not good}.$$
--
--   Thus no advised causal teacher can have both actual-run legality and pointwise honesty outside a polynomial-count exceptional set. The conclusion permits either legality or honesty to fail; it does not assert that every bad input has an illegal reply or that every bad input has a dishonest reply. The selector-hardness premise is explicit and is not proved here.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 winning causal games; Section3.1 pp20–21 actual teacher simulation and polynomial advice; AppendixA pp39–40 finite exceptions. Derived robust obstruction combining advised actual-run selector extraction with bounded-total-search failure counting; explicit no-advised-selector premise.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_contract_failures (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length → ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ Good x) ∧ p.eval n<V.card := by sorry
