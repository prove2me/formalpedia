-- Prove2me | Theorems.hex_e8.hex_0a.Thm_SparseRatInterp_claim_3_2
-- name    : SparseRatInterp.claim_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:09:01.312302+00:00
-- url     : https://prove2.me/theorems/e80abb22-2f4c-4ff7-8a17-b68b38081ce7
-- title:
--   Claim 3.2 — the coefficient matrix of $u^kf_j$ ($k<\delta$) on $1,u,\dots,u^{2\delta-1}$ has rank $2\delta$
-- statement:
--   Let $K$ be a field and $f_1,\dots,f_N\in K[u]$ with $\gcd(f_1,\dots,f_N)=1$ and $\delta=\max_j\deg f_j\ge1$. Let $M$ be the matrix with $2\delta$ rows, indexed by the coefficients of $1,u,\dots,u^{2\delta-1}$, and $N\delta$ columns equal to the coefficient vectors of
--
--   $$
--   u^kf_j,\qquad 1\le j\le N,\quad 0\le k<\delta .
--   $$
--
--   Then $M$ has rank $2\delta$.
--
--   **Formalization Note** In the paper $K=E(x)$; the statement is for an arbitrary field. The columns are indexed by `Fin N × Fin δ`.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Claim 3.2, p. 11 (in the proof of Lemma 3.1)

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem claim_3_2 {K : Type} [Field K] (N δ : ℕ) (f : Fin N → Polynomial K)
    (hgcd : ∀ c : Polynomial K, (∀ j, c ∣ f j) → IsUnit c)
    (hδ : δ = Finset.univ.sup fun j => (f j).natDegree) (hδ1 : 1 ≤ δ) :
    (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) =>
        (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r).rank = 2 * δ := by sorry

end SparseRatInterp
