-- Prove2me | Theorems.hex_f4.hex_6c.Thm_SparseRatInterp_lemma_4_8_system
-- name    : SparseRatInterp.lemma_4_8_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:36:36.408309+00:00
-- url     : https://prove2.me/theorems/f46ccfbe-5d7b-5616-8b3a-4fa9b6303b75
-- title:
--   Lemma 4.8 (proof) — in characteristic zero the solutions of $\partial_\zeta P=L_\zeta P$ of degree $\le\delta$ are exactly the scalar multiples of $B$
-- statement:
--   Suppose $F$ has characteristic zero. Let $b\in\mathcal P(n,s,d)$ be non-zero, $m,\Gamma$ as in (4), $B=b(\Gamma)$, $\delta=(3m+n)nd$, and for $\zeta\in\{z_1,z_2,z_3,z_4\}$ let
--
--   $$
--   L_\zeta(z)=\frac{\partial_\zeta B(z)}{B(z)}=\sum_{i=1}^{n}L_i(z)\,\partial_\zeta\Gamma_i(z),\qquad L_i=\frac{(\partial_{x_i}b)(\Gamma)}{B}.
--   $$
--
--   Then the space of polynomials $P\in F[z]$ of total degree at most $\delta$ with
--
--   $$
--   \partial_\zeta P-L_\zeta P=0\qquad\text{for all }\zeta\in\{z_1,z_2,z_3,z_4\}
--   $$
--
--   is one-dimensional and spanned by $B$.
--
--   **Formalization Note** The prime is any prime in $[m,2m]$ and the nodes any distinct elements. The equations are stated with the denominator $B$ cleared: $B\,\partial_\zeta P=P\sum_i(\partial_{x_i}b)(\Gamma)\,\partial_\zeta\Gamma_i$. The statement is the equivalence, for $P$ of total degree at most $\delta$, between these four equations and $P=cB$ for some $c\in F$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), eqs. (14), (15) and the proof of Lemma 4.8, p. 16

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_8_system {F : Type} [Field F] [CharZero F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (b : MvPolynomial (Fin n) F) (hb : b ≠ 0) (hbP : InP s d b)
    (P : MvPolynomial (Fin 4) F) (hP : P.totalDegree ≤ paramDelta n s d) :
    (∀ ζ : Fin 4,
        bind₁ (ksGen n (paramM n s d) q α β) b * pderiv ζ P =
          P * ∑ i : Fin n, bind₁ (ksGen n (paramM n s d) q α β) (pderiv i b) *
            pderiv ζ (ksGen n (paramM n s d) q α β i)) ↔
      ∃ c : F, P = C c * bind₁ (ksGen n (paramM n s d) q α β) b := by sorry

end SparseRatInterp
