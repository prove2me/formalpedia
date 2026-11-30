-- Prove2me | Theorems.hex_f1.hex_51.Thm_FullHolant_Supplement_eq_F_34_two_copy_contraction
-- name    : FullHolant.Supplement.eq_F_34_two_copy_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:13.880129+00:00
-- url     : https://prove2.me/theorems/f151cfec-7ba3-5e09-9c29-e0418e06eba3
-- title:
--   Equation (F.34) — value of a labelled two-copy contraction $C_{A,B,\pi}$ of an arity-six mountain
-- statement:
--   This is Equation (F.34) of Definition F.8.3: the value of a labelled two-copy contraction of an arity-six mountain.
--
--   Let $U=[6]$ and let
--   $$M=a\,\delta_{0^6}+b\,\delta_{1^6}+Q,$$
--   where $Q$ is supported on weight-three strings with coefficients $q_S=Q(\mathbf 1_S)$ for $S\in\binom U3$. A string is identified with its support $Z\subseteq U$.
--
--   Choose two-element external sets $A,B\subseteq U$ and put $I_A=U\setminus A$, $I_B=U\setminus B$. Let $\pi$ be a permutation of $U$ with $\pi(I_A)\subseteq I_B$; its restriction is a bijection $I_A\to I_B$. The contraction $C_{A,B,\pi}$ takes two copies of $M$, with supports $Z_1,Z_2$. It leaves $A$ external on the first copy and $B$ external on the second, and joins each $r\in I_A$ on the first copy to $\pi(r)$ on the second by an $X$-edge, which forces $\pi(r)\in Z_2\iff r\notin Z_1$.
--
--   For external assignments with supports $A_x\subseteq A$ and $B_y\subseteq B$ satisfying $|A_x|+|B_y|=2$,
--   $$C_{A,B,\pi}(x,y)=ab\,\mathbf 1\bigl[(A_x,B_y)\in\{(\emptyset,B),(A,\emptyset)\}\bigr]+\sum_{\substack{T\subseteq I_A\\|T|=3-|A_x|}}q_{A_x\cup T}\;q_{B_y\cup(I_B\setminus\pi(T))}.$$
--   Here
--   $$C_{A,B,\pi}(x,y)=\sum_{\substack{Z_1\cap A=A_x,\ Z_2\cap B=B_y\\ \pi(r)\in Z_2\iff r\notin Z_1\ (r\in I_A)}}M(Z_1)\,M(Z_2).$$
--
--   The first term comes from complementary endpoint choices on the two copies; the sum comes from two central assignments. Together with the fifteen one-copy contractions (F.33), these are the arrays to which Theorem F.A.4 is applied in Lemma F.8.4.
--
--   The same equation appears as (F.58) in Appendix F.A.2.2. It is formalized over the platform's gadget definitions in [eq_F_58_twocopy_array](p2m:theorem/60c6ef92-5411-519a-b776-daf44c127476); the present statement is a self-contained version that uses no definitions.
--
--   **Formalization Note.** Strings on $U$ are `Finset (Fin 6)`. The mountain is any function $M$ with $M(Z)=a[Z=\emptyset]+b[Z=U]+q_Z[|Z|=3]$. The bijection $I_A\to I_B$ is given as a permutation $\pi$ of `Fin 6` with $\pi(r)\notin B$ for $r\notin A$, and $\pi(T)$ is `T.map π.toEmbedding`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Definition F.8.3, Equation (F.34), p.F-58 (PDF p.76).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem eq_F_34_two_copy_contraction (a b : ℂ) (q : Finset (Fin 6) → ℂ) (M : Finset (Fin 6) → ℂ)
    (hM : ∀ Z, M Z = (if Z = ∅ then a else 0) + (if Z = univ then b else 0) +
      (if Z.card = 3 then q Z else 0))
    (A B Ax By : Finset (Fin 6)) (π : Fin 6 ≃ Fin 6)
    (hA : A.card = 2) (hB : B.card = 2) (hAx : Ax ⊆ A) (hBy : By ⊆ B)
    (hwt : Ax.card + By.card = 2) (hπ : ∀ r, r ∉ A → π r ∉ B) :
    (∑ Z₁ : Finset (Fin 6), ∑ Z₂ : Finset (Fin 6),
        if Z₁ ∩ A = Ax ∧ Z₂ ∩ B = By ∧ (∀ r, r ∉ A → (π r ∈ Z₂ ↔ r ∉ Z₁))
        then M Z₁ * M Z₂ else 0) =
      a * b * ((if Ax = ∅ ∧ By = B then 1 else 0) + (if Ax = A ∧ By = ∅ then 1 else 0)) +
      ∑ T ∈ (univ \ A).powersetCard (3 - Ax.card),
        q (Ax ∪ T) * q (By ∪ ((univ \ B) \ T.map π.toEmbedding)) := by sorry

end FullHolant.Supplement
