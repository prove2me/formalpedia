-- Prove2me | Theorems.hex_f2.hex_3d.Thm_StudentTeacher976_Adaptivity_advised_causal_oracle_reader_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_causal_oracle_reader_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:23:16.750151+00:00
-- url     : https://prove2.me/theorems/f23d225c-3545-5e1a-a858-6034a2f5abe9
-- title:
--   Partial advised implementation of a causal oracle reader
-- statement:
--   Fix a hierarchy level $i$, an arbitrary Boolean oracle $O$, pure polynomial-time query and call-flag programs $Q,C$, and a polynomial clock $p$. Let $A$ be any set of inputs; no decision algorithm for $A$ is assumed.
--
--   For every input $x$, let $a_t(x)$ be the mathematical answer prefix determined by
--
--   $$a_0(x)=\epsilon,$$
--
--   $$a_{t+1}(x)=a_t(x)\mathbin{\|}
--   \begin{cases}
--   [O(Q(\langle x,1^t,a_t(x)\rangle))],&C(\langle x,1^t,a_t(x)\rangle)=1,\\
--   [0],&C(\langle x,1^t,a_t(x)\rangle)=0.
--   \end{cases}$$
--
--   Suppose a fixed advised program $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ returns the correct oracle bit on every flagged step of this run for inputs in $A$. Its input contains the original input, step number, preceding answer prefix and current query:
--
--   $$x\in A,\quad t<p(|x|),\quad C(\langle x,1^t,a_t(x)\rangle)=1$$
--
--   $$\Longrightarrow\quad
--   F(\langle x,1^t,a_t(x),Q(\langle x,1^t,a_t(x)\rangle)\rangle)_0
--   =O(Q(\langle x,1^t,a_t(x)\rangle)).$$
--
--   Then there is one globally clocked advised program $R$ at the same hierarchy level with
--
--   $$x\in A\quad\Longrightarrow\quad R(x)=\langle x,a_{p(|x|)}(x)\rangle.$$
--
--   The reply implementation may depend on the full preceding answer history. Its correctness is required only on the stated run domain and only at actual flagged calls. No complexity assumption on $O$ is imposed.
--
--   **Formalization Note.** The mathematical sequence is an explicit parameter with its initial and recurrence equations; no computability of that sequence is assumed. Query indices are unary and start at zero. Each advised program has a fixed polynomial advice bound and one advice word per original input length. The constructed program halts on every raw input, including those outside $A$, while its agreement with the specified oracle run is asserted on $A$. The first output bit defaults to false.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp.20–21, especially Algorithm1 p.21 (length-uniform known-witness advice and simulation of the fixed student), with Definition1.2 p.7 causal history dependence. Derived conditional simulation interface: a supplied advised reply program correct on actual flagged prefixes of a specified domain suffices to recover the whole polynomial transcript. No generic teacher implementation or arbitrary-presentation translation is inferred.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_causal_oracle_reader_on_domain (i : ℕ) (O : Oracle) (Q : Word → Word) (C : Word → Bool)
    (hQ : ComputableTidilyInPolyTime Q encBits encBits)
    (hC : ComputableTidilyInPolyTime C encBits encBool)
    (F : Word → Word) (hF : InFPAdvice i F) (p : Polynomial ℕ) (A : Set Word)
    (a : Word → ℕ → Word) (hinit : ∀ x,a x 0=[])
    (hnext : ∀ x t,a x (t+1)=a x t++[if C (tup [x,List.replicate t true,a x t]) then
      O (Q (tup [x,List.replicate t true,a x t])) else false])
    (hcorrect : ∀ x∈A,∀ t<p.eval x.length,C (tup [x,List.replicate t true,a x t])=true →
      (F (tup [x,List.replicate t true,a x t,Q (tup [x,List.replicate t true,a x t])])).headD false=
        O (Q (tup [x,List.replicate t true,a x t]))) :
    ∃ R : Word → Word,InFPAdvice i R ∧ ∀ x∈A,R x=tup [x,a x (p.eval x.length)] := by sorry
