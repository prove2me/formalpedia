-- Prove2me | Theorems.hex_f5.hex_17.Thm_StudentTeacher976_Adaptivity_advised_winning_presentations_of_hard_relations_have_linear_refutation_width
-- name    : StudentTeacher976.Adaptivity.advised_winning_presentations_of_hard_relations_have_linear_refutation_width
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:02:54.395798+00:00
-- url     : https://prove2.me/theorems/f517e6b5-8fbf-5ebd-9505-bd1a41addef3
-- title:
--   Advised winning presentations of advice-hard relations need nonconstant refutation width
-- statement:
--   Fix a hierarchy level $i$ and a faithful level-$i$ refutable presentation $P$ of a relation $R$. Assume explicitly that no original-level advised selector solves $R$ on every input:
--
--   $$\neg\exists S\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\quad\forall x\ R(x,S(x)).$$
--
--   Let $r,q$ be polynomial-time unary resource functions. Suppose an original-level advised student has the prescribed shape and wins $P$ against every complete legal history. Then the refutation-length polynomial cannot be constant:
--
--   $$c_P\ne b\qquad\text{for every fixed }b\in\mathbb N.$$
--
--   Under the published convention that $c_P$ has natural-number coefficients, this also implies
--
--   $$\forall n\ge0\quad n\le c_P(n).$$
--
--   The machine and advice family of the student are fixed before all serialized calls, and the selector obstruction uses one polynomially bounded advice word per original input length. No hierarchy decision-hardness assumption is added or used to infer the selector obstruction.
--
--   This gives a necessary width condition for a winning presentation of an explicitly advice-hard search relation. It does not construct a separator for the main theorem or compare arbitrary presentations.
--
--   **Formalization Note.** The displayed linear inequality uses the natural-coefficient polynomial convention for exact certificate widths. It is not asserted here for arbitrary rational-coefficient or other integer-valued length functions outside that convention. The nonconstant-width obstruction itself comes from the operational finite-width refuter argument.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7 polynomial reply widths and uniform students; §3.1 pp.19–21 simulation from available teacher replies. Derived width obstruction using finite constant-width exhaustive refutation and same-level advised honest-teacher simulation. The linear inequality additionally uses the published natural-coefficient polynomial width convention.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_winning_presentations_of_hard_relations_have_linear_refutation_width (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬∃ S : Word→Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    (¬∃ b : ℕ,P.refutationLength=Polynomial.C b) ∧ ∀ n,n≤P.refutationLength.eval n := by sorry
