-- Prove2me | Theorems.hex_ea.hex_40.Thm_APSCounting893_Main_weighted_parameter_specialization
-- name    : APSCounting893.Main.weighted_parameter_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:23:11.415082+00:00
-- url     : https://prove2.me/theorems/ea4032f6-d1ee-58b3-848f-01cf72b03ca5
-- title:
--   Weighted APS is equivalent to APS at an exact algebraic parameter
-- statement:
--   Let $F:\mathbb C^n\to\mathbb C^m$ be a polynomial map whose output degrees are at most $D$. Let $g\in\mathbb C[T]$ have positive degree $d$, and select an input coordinate $j$. Define
--   $$
--   G(Y)=\left(F(Y),\ g(Y_j),\ \bigl(g(Y_j)Y_i^{dD}\bigr)_{i=1}^n\right).
--   $$
--   For $\beta\in\mathbb C$, let $F_{j,\beta}$ be the polynomial map obtained by substituting $\beta$ for the $j$-th input coordinate, retaining the same $n$ coordinate labels. Then
--   $$
--   \operatorname{APS}(G)
--   \iff
--   \exists\beta\in\mathbb C,\quad
--   g(\beta)=0\ \text{ and }\ \operatorname{APS}(F_{j,\beta}).
--   $$
--   Here APS is membership of the origin in the actual Zariski closure of the polynomial image. No monicity or squarefreeness hypothesis is imposed on $g$, and no boundedness condition is imposed on approximate inputs.
--
--   This is the geometric correctness assertion for a weighted algebraic-parameter reduction. It supplies the specialization step needed when lifting power-basis number-field coefficients to rational polynomials in a parameter. It does not assert an encoding or running-time bound for constructing the system.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension; Theorem 3.11, printed p. 13, approximate vanishing and Zariski closure; Proposition 4.5, printed p. 18, residue specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The weighted system and its equivalence are a derived implementation lemma for coefficient lifting, with pole control established by the separately proved algebraic-parameter specialization theorem.

import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.weighted_parameter_specialization {n m : ℕ}
    (F : PolynomialMap ℂ n m) (g : Polynomial ℂ) (j : Fin n) (D : ℕ)
    (hDegreeG : 0 < g.natDegree) (hDegree : ∀ k,(F k).totalDegree ≤ D) :
    hasAPS (weightedParameterSystem F g j D) ↔
      ∃ β : ℂ,g.eval β=0 ∧ hasAPS (specializeParameterMap F j β) := by sorry
