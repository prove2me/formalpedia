-- Prove2me | Theorems.hex_fa.hex_79.Thm_SparseRatInterp_observation_2_13
-- name    : SparseRatInterp.observation_2_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:05:46.646623+00:00
-- url     : https://prove2.me/theorems/fa79a00d-e2f7-445c-815e-87751108c615
-- title:
--   Observation 2.13 — $\deg G^{KS}_{(m)}\le(m-1)+(n-1)+1+(q-1)<3m+n$
-- statement:
--   Let $q$ be a prime in $[m,2m]$ and let the nodes $\alpha_1,\dots,\alpha_m$ and $\beta_1,\dots,\beta_n$ be distinct. Each coordinate of the Klivans–Spielman generator $G^{KS}_{(m)}(t,y,z,w)$ has total degree at most
--
--   $$
--   (m-1)+(n-1)+1+(q-1)<3m+n .
--   $$
--
--   **Formalization Note** The statement is for every coordinate `k : Fin n` of `ksGen n m q α β`.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Observation 2.13, p. 10

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem observation_2_13 {F : Type} [Field F] (n m q : ℕ)
    (hq : q.Prime) (hmq : m ≤ q) (hq2 : q ≤ 2 * m)
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α) (hβ : Function.Injective β)
    (k : Fin n) :
    (ksGen n m q α β k).totalDegree ≤ (m - 1) + (n - 1) + 1 + (q - 1) ∧
      (m - 1) + (n - 1) + 1 + (q - 1) < 3 * m + n := by sorry

end SparseRatInterp
