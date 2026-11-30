-- Prove2me | Theorems.hex_df.hex_8b.Thm_APSCounting893_Main_initial_system_jacobian_inverse_entry
-- name    : APSCounting893.Main.initial_system_jacobian_inverse_entry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:22.349188+00:00
-- url     : https://prove2.me/theorems/df8bc05f-31de-5396-9ad5-78d3ee8fe7f3
-- title:
--   Explicit entries of the initial-system inverse Jacobian
-- statement:
--   Let $A_0,\ldots,A_{n-1}\subset\mathbb Q$ be pairwise disjoint finite sets and choose $r_i\in A_i$. Let $x(r)$ be the lower coefficients of $\prod_i(T-r_i)$ and set
--   $$G_a(X)=\prod_{k\in A_a}\left(k^n+\sum_{b<n}k^bX_b\right),\qquad J_{ab}=\frac{\partial G_a}{\partial X_b}(x(r)).$$
--   Then every inverse entry is given by
--   $$(J^{-1})_{ij}=
--   \frac{[T^i]\prod_{k\ne j}(T-r_k)}
--   {\left(\prod_{k\ne j}(r_j-r_k)\right)
--    \left(\prod_{k\in A_j\setminus\{r_j\}}\prod_{\ell<n}(k-r_\ell)\right)}.$$
--   The disjoint-block hypotheses ensure that the displayed denominator is nonzero. The formula gives explicit linear-factor products and coefficient extraction for the inverse used in shifting and scaling the homotopy system.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.1 and Lemmas 5.2–5.3, printed p. 33 / PDF p. 35; Definition 5.8 and Lemma 5.10, printed pp. 36–38 / PDF pp. 38–40, https://arxiv.org/pdf/2602.17904. Supporting initial-system identity for Corollary 5.13, invoked in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_system_jacobian_inverse_entry {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i)
    (i j : Fin n) :
    let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun a b=>MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
    J⁻¹ i j=
      (∏ k ∈ Finset.univ.erase j,(Polynomial.X-Polynomial.C (r k))).coeff i.val /
      ((∏ k ∈ Finset.univ.erase j,(r j-r k))*
        ∏ k ∈ (A j).erase (r j),∏ l : Fin n,(k-r l)) := by sorry
