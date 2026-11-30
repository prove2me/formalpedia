-- Prove2me | Theorems.hex_f4.hex_6a.Thm_APSCounting893_Main_initial_system_roots_all_extensions
-- name    : APSCounting893.Main.initial_system_roots_all_extensions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:34:55.237023+00:00
-- url     : https://prove2.me/theorems/f46a92a9-0983-4f16-af42-69353d116558
-- title:
--   Exact roots of the initial resultant homotopy system
-- statement:
--   Let $A_0,\ldots,A_{n-1}$ be pairwise disjoint finite sets of rational numbers. Set
--   $$\ell_k(x)=k^n+\sum_{j=0}^{n-1}k^jx_j,\qquad g_i(x)=\prod_{k\in A_i}\ell_k(x).$$
--   For a selection $r_i\in A_i$, let $\xi(r)$ be the vector of lower coefficients of the monic polynomial $\prod_i(T-r_i)$.
--
--   Over every field $K$ containing $\mathbb Q$, the complete solution set of the initial system is
--   $$V_K(g_0,\ldots,g_{n-1})=\{\xi(r):r_i\in A_i\}.$$
--   Distinct selections give distinct coordinate vectors, also after embedding into $K$. In particular all roots are rational and no new solutions appear in algebraic extensions.
--
--   This is the structural form of the source's initial-system root lemma. Its blocks $A_i$ are disjoint consecutive integer intervals, which satisfy precisely the disjointness condition used here. The empty-block and zero-variable cases are included.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.1 and Lemma 5.2, printed p. 33 / PDF p. 35, https://arxiv.org/pdf/2602.17904. The proof there uses invertibility of the Vandermonde system; expressing its solution as lower coefficients of the monic product is the equivalent explicit construction used here. These initial systems enter Corollary 5.13 and Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_system_roots_all_extensions {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) :
    (∀ x : Fin n → K,
      (∀ i : Fin n,MvPolynomial.eval x
        (MvPolynomial.map (algebraMap ℚ K) (initialAffineSystemEquation (A i)))=0) ↔
        ∃ r : Fin n → ℚ,(∀ i,r i ∈ A i) ∧
          x=(fun j=>algebraMap ℚ K (initialRootCoordinates r j))) ∧
      (∀ (r s : Fin n → ℚ),(∀ i,r i ∈ A i) → (∀ i,s i ∈ A i) →
        (fun j=>algebraMap ℚ K (initialRootCoordinates r j))=
          (fun j=>algebraMap ℚ K (initialRootCoordinates s j)) → r=s) := by sorry
