-- Prove2me | Theorems.hex_f0.hex_f4.Thm_SparseRatInterp_lemma_4_1
-- name    : SparseRatInterp.lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:10:19.447004+00:00
-- url     : https://prove2.me/theorems/f0f4f5d1-5a4f-4596-8cda-f36eaca870fe
-- title:
--   Lemma 4.1 — the hybrid generators keep $b$ non-zero and keep $\gcd(b,a_1,\dots,a_N)=1$ in $F(y,z)[u]$
-- statement:
--   Let $m,\Gamma$ be as in (4), let $y$ be an independent copy of the seed variables $z$, and let
--
--   $$
--   H_i(y,z)=(\Gamma_1(y),\dots,\Gamma_i(y),\Gamma_{i+1}(z),\dots,\Gamma_n(z)),\qquad
--   R_i(y,z,u)=(\Gamma_1(y),\dots,\Gamma_{i-1}(y),u,\Gamma_{i+1}(z),\dots,\Gamma_n(z)).
--   $$
--
--   Suppose $b,a_1,\dots,a_N\in\mathcal P(n,s,d)$, $b\ne0$, and $\gcd(b,a_1,\dots,a_N)=1$. Then $b(H_i)\ne0$ for every $0\le i\le n$, and, for each $1\le i\le n$,
--
--   $$
--   \gcd\bigl(b(R_i),a_1(R_i),\dots,a_N(R_i)\bigr)=1\quad\text{in }F(y,z)[u].
--   $$
--
--   **Formalization Note** The prime is any prime in $[m,2m]$ and the nodes any distinct elements. The polynomials $b(R_i)$, $a_j(R_i)$ are elements of $F[y,z][u]$ and the joint gcd is taken after base change to the fraction field of $F[y,z]$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 4.1 and eqs. (6), (7), pp. 12–13

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_1 {F : Type} [Field F] (n s d N q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (b : MvPolynomial (Fin n) F) (a : Fin N → MvPolynomial (Fin n) F)
    (hb : b ≠ 0) (hbP : InP s d b) (haP : ∀ j, InP s d (a j)) (hgcd : JointCoprime b a) :
    (∀ i : ℕ, i ≤ n → bind₁ (hybH n (paramM n s d) q α β i) b ≠ 0) ∧
    ∀ i : Fin n,
      JointCoprime
        ((MvPolynomial.aeval (hybR n (paramM n s d) q α β i) b).map
          (algebraMap (MvPolynomial (Fin 8) F) (FractionRing (MvPolynomial (Fin 8) F))))
        (fun j => (MvPolynomial.aeval (hybR n (paramM n s d) q α β i) (a j)).map
          (algebraMap (MvPolynomial (Fin 8) F) (FractionRing (MvPolynomial (Fin 8) F)))) := by sorry

end SparseRatInterp
