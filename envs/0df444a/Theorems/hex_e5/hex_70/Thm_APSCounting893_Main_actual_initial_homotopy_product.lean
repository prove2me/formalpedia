-- Prove2me | Theorems.hex_e5.hex_70.Thm_APSCounting893_Main_actual_initial_homotopy_product
-- name    : APSCounting893.Main.actual_initial_homotopy_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:31:00.610376+00:00
-- url     : https://prove2.me/theorems/e570bc52-927c-5319-a0a1-90028ce0abff
-- title:
--   Actual initial-system homotopy resultant product
-- statement:
--   Let $K$ be an algebraically closed field of characteristic zero containing an injective image $\iota$ of $\mathbb Q[[t]]$. Let $A_i\subset\mathbb Q$ be pairwise disjoint finite sets, with $d_i=|A_i|>0$ for $i\le N$. Let $F_{j,i}$ be compatible homogeneous forms of degrees $d_i$ in $j+1$ coordinates, so $F_{j+1,i}(X,0)=F_{j,i}(X)$. Put
--   $$G_{j,i}(X)=\prod_{k\in A_i}\sum_{a=0}^j k^aX_a,\qquad
--   H_{j,i}=(1-t)G_{j,i}+tF_{j,i},$$
--   with coefficients mapped into $K$ by the actual series embedding.
--
--   There exist finite sets $P_j\subset K^{j+1}$ of actual common roots of the first $j$ forms, normalized by $p_j=1$, with $|P_j|=\prod_{i<j}d_i$, such that the actual normalized resultant satisfies
--   $$\operatorname{Res}(H_N)=
--   H_{0,0}(1)^{\prod_{k=1}^Nd_k}
--   \prod_{j=1}^N\left(\prod_{p\in P_j}H_{j,j}(p)\right)^{\prod_{k=j+1}^Nd_k}.$$
--
--   The root sets are constructed from the actual formal homotopy lifts. The factorization is a conclusion of the theorem and uses the normalized universal integer resultant; no resultant factorization or abstract root oracle is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.5 and Lemmas 5.6–5.7, printed pp. 35–36 (PDF pp. 37–38), with initial system from Definition 5.1 and Lemma 5.2, printed p. 33, https://arxiv.org/pdf/2602.17904. This proves the actual homotopy product used in Lemma 5.12. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.actual_initial_homotopy_product
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K:=fun j i=>
      MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
        ((1-MvPolynomial.C Polynomial.X)*
          MvPolynomial.map Polynomial.C ((∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i))
    ∃ P : (j : ℕ) → Finset (Fin (j+1) → K),
      (∀ j,(P j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ p∈P j,p (Fin.last j)=1 ∧
        ∀ i : Fin j,MvPolynomial.eval p (H j i.castSucc)=0) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N)=
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ p∈P (j+1),MvPolynomial.eval p (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by sorry
