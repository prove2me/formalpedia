-- Prove2me | Theorems.hex_dd.hex_fd.Thm_PvsNP_Correlation_adaptive_affine_tests_with_lp_leaves
-- name    : PvsNP.Correlation.adaptive_affine_tests_with_lp_leaves
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T07:02:32.739514+00:00
-- url     : https://prove2.me/theorems/ddfdf56f-65cd-5568-84ca-7e4d62b868eb
-- title:
--   Correlation optimization after adaptive parallel affine tests still needs large LPs at the leaves
-- statement:
--   Consider exact maximization of a quadratic form over Boolean vectors. On input a real linear functional $X$ on $n\times n$ matrices, the required answer is
--   $$
--   H_n(X)=\max_{b\in\{0,1\}^n} X(bb^\top).
--   $$
--   Allow $d$ adaptive rounds of $w$ parallel affine tests. A test asks whether $c+X(p)>0$ for a real constant $c$ and an arbitrary real matrix $p$. A round may depend arbitrarily on the entire preceding transcript. There is no bound on the number of nodes.
--
--   At each leaf choose a separate linear program with $s$ scalar inequalities, arbitrary linear equations and an attained maximum. The feasible set is fixed on that leaf. Its objective, including the constant term, is affine in the feasible point for fixed input and affine in the input on that leaf for each feasible point. The LP value must equal $H_n(X)$ for every input reaching that leaf. Empty leaves impose no correctness requirement.
--
--   Let $m,h$ be natural numbers. If
--   $$
--   w<(m+1)^h,\qquad (m+1)(1+2h)^d\le n,
--   $$
--   then $s\,2^m\ge 3^m$.
--
--   In particular polynomial parallel width and $o(\log n)$ rounds still require an exponential number of inequalities in $\lfloor\sqrt n\rfloor$ for sufficiently large $n$. The restrictions on rounds and the single final LP are essential to the scope of this result. The theorem gives no separation for unrestricted polynomial time.
-- source:
--   Original restricted-model lower bound. The proof of the final LP bound uses the disjoint-pair counting argument of Kaibel and Weltge, A Short Proof that the Extension Complexity of the Correlation Polytope Grows Exponentially, https://arxiv.org/abs/1307.3543 (proof of the main theorem). Motivation for the model comes from Black et al., https://hexagonmath.org/2612.00451v1 (abstract, equivalence of ReLU and virtual LP representations). Neither reference is assumed as an axiom.

import Mathlib
set_option autoImplicit false

theorem PvsNP.Correlation.adaptive_affine_tests_with_lp_leaves
    (E B : Type) [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
    (m n d w h s : ℕ) (few : w < (m+1)^h) (room : (m+1)*(1+2*h)^d ≤ n) :
    let Point := Fin n → Fin n → ℝ
    let Score := Point →ₗ[ℝ] ℝ
    let vertex := fun (b : Fin n → Bool) (i j : Fin n) =>
      (if b i then (1:ℝ) else 0) * (if b j then (1:ℝ) else 0)
    ∀ T : ℕ → Set Score → Prop,
    T d Set.univ →
    (∀ j P, T (j+1) P → ∃ (c : Fin w → ℝ) (p : Fin w → Point),
      ∀ b : Fin w → Bool, T j {X | X ∈ P ∧ ∀ i, decide (0 < c i + X (p i)) = b i}) →
    (∀ P, T 0 P →
      ∃ (form : Fin s → E →ₗ[ℝ] ℝ) (rhs : Fin s → ℝ) (eqn : E →ₗ[ℝ] B) (target : B)
        (l : Score → E →ₗ[ℝ] ℝ) (a v : Score → ℝ),
      let Y := {y : E | eqn y = target ∧ ∀ i, form i y ≤ rhs i}
      (∀ y ∈ Y, ∃ (c : ℝ) (p : Point), ∀ X ∈ P, l X y + a X = c + X p) ∧
      ∀ X ∈ P, ((∀ b, X (vertex b) ≤ v X) ∧ (∃ b, X (vertex b) = v X)) ∧
        (∀ y ∈ Y, l X y + a X ≤ v X) ∧ (∃ y ∈ Y, l X y + a X = v X)) →
    3^m ≤ s * 2^m := by sorry
