-- Prove2me | Theorems.hex_fd.hex_03.Thm_StudentTeacher976_Adaptivity_advised_causal_history_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_causal_history_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:34:20.17162+00:00
-- url     : https://prove2.me/theorems/fd03cca0-ad82-56fe-a117-be090ce073ea
-- title:
--   Causal history simulation with polynomial advice and actual reply bounds
-- statement:
--   Fix a hierarchy level $i$, a polynomial reply-width bound $b$, and polynomial-time round and query functions $r,q$. Let $f$ be a student and $\theta$ a causal teacher, both computed at level $i$ with polynomial advice. A teacher call receives the input, round number, entire preceding history and current simultaneous candidate batch. Let $D$ be an arbitrary set of input words, and form the actual history
--
--   $$H_x(0)=[],\qquad H_x(t+1)=H_x(t)\mathbin{+\!+}[\theta(x,t,H_x(t),f(x,t,H_x(t)))].$$
--
--   Assume only that, on inputs in $D$ and actual prefixes before the round budget, each teacher batch has $q(\max\{1,|x|\})$ replies and every reply has length exactly $b(|x|)$. Then one polynomially clocked oracle function with length-uniform polynomial advice realizes the complete encoded history on $D$:
--
--   $$\exists U\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\quad\forall x\in D,\quad U(x)=\operatorname{encode}(x,H_x(r(\max\{1,|x|\}))).$$
--
--   The encoding retains the original input and every ordered reply batch. No relation presentation, candidate-count condition, winning property or teacher honesty is required. The advice is chosen before all inputs of a given length; it may not depend on the individual input or transcript. The global clock applies to every raw input, although agreement with the unrestricted history is claimed only on $D$, which need not be decidable.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal interaction; Section3.1 pp20–21 polynomial-time simulation of the fixed teacher with supplied witness advice. Derived simulation lemma with explicit advised realizers and actual reply-length bounds, independent of winning and honesty.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_causal_history_on_domain (i : ℕ) (b : Polynomial ℕ) (r q : ℕ → ℕ)
    (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=resource q x.length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=b.eval x.length) →
    ∃ U : Word → Word,InFPAdvice i U ∧ ∀ x∈domain,
      U x=tup [x,tup ((H x (resource r x.length)).map tup)] := by sorry
