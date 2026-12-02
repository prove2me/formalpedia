-- Prove2me | Theorems.hex_ef.hex_e0.Thm_StudentTeacher976_Adaptivity_finite_honest_causal_teacher_extension
-- name    : StudentTeacher976.Adaptivity.finite_honest_causal_teacher_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:43:38.933219+00:00
-- url     : https://prove2.me/theorems/efe07d87-fcf8-5195-8796-4091a3707c2b
-- title:
--   Finite honest reply tables extend to a next-level causal teacher
-- statement:
--   Let $P$ be a faithful refutable presentation of a total search relation $R$ at hierarchy level $i$. A causal teacher receives an input $x$, a round $t$, the preceding reply history $H$ and the current simultaneous candidate batch $C$. Its canonical machine record is
--
--   $$s(x,t,H,C)=\langle x,1^{t+1},\langle H\rangle,\langle C\rangle\rangle.$$
--
--   Fix a finite set $A$ of records and a prescribed reply-list function $V$. Suppose each prescribed reply at a canonical record in $A$ has the same number of entries as $C$, every entry has the exact certificate width of $P$ at $x$, and it refutes every invalid indexed candidate. The last condition is stated as pointwise honesty:
--
--   $$j<|C|\ \land\ P(x,C_j,V(s)_j)\ \Longrightarrow\ R(x,C_j).$$
--
--   Then these finite prescriptions extend to a globally legal pointwise honest causal teacher $\theta$, computed by one fixed next-level oracle program:
--
--   $$\exists T\in\mathrm{FP}^{\Sigma_{i+1}^p}\quad
--   \forall x,t,H,C\quad T(s(x,t,H,C))=\langle\theta(x,t,H,C)\rangle.$$
--
--   For every canonical record in $A$, its reply is exactly the prescription:
--
--   $$s(x,t,H,C)\in A\quad\Longrightarrow\quad\theta(x,t,H,C)=V(s(x,t,H,C)).$$
--
--   On every other canonical record, the teacher still has exactly $|C|$ replies, exact certificate widths and pointwise honesty. Its machine halts within one polynomial clock on all bit strings, including malformed records. The finite table and every machine constant are fixed before all inputs.
--
--   This is a finite interpolation principle for operational counterexample teachers. Its computation uses hierarchy level $i+1$; it gives no original-level teacher or original-level refutation translator. The finite prescriptions need only satisfy the stated semantic legality and honesty conditions; no efficient procedure for producing the finite table is assumed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (causal simultaneous-query teacher interaction), §3.1 p20 (fixing a teacher and following a finite execution). Derived finite honest-teacher interpolation proposition, using the standard one-higher-level exact refutation search. The statement explicitly retains level i+1 and does not attribute an original-level teacher construction to the source.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.finite_honest_causal_teacher_extension (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (A : Finset Word) (V : Word→List Word)
    (hA : ∀ (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word),
      tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]∈A →
      (V (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])).length=C.length ∧
      (∀ z∈V (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]),
        z.length=P.refutationLength.eval x.length) ∧
      ∀ j,j<C.length →
        P.test x (C.getD j [])
          ((V (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])).getD j []) →
        R x (C.getD j [])) :
    ∃ (teacher : Word→ℕ→List (List Word)→List Word→List Word) (T : Word→Word),
      InFP (i+1) T ∧
      (∀ x t H C,T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=
        tup (teacher x t H C)) ∧
      (∀ x t H C,(teacher x t H C).length=C.length ∧
        ∀ z∈teacher x t H C,z.length=P.refutationLength.eval x.length) ∧
      (∀ x t H C j,j<C.length →
        P.test x (C.getD j []) ((teacher x t H C).getD j []) → R x (C.getD j [])) ∧
      ∀ x t H C,tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]∈A →
        teacher x t H C=V (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]) := by sorry
