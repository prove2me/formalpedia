-- Prove2me | Theorems.hex_e7.hex_01.Thm_IDPDilation_integral_polytope_dilation_idp
-- name    : IDPDilation.integral_polytope_dilation_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:20:19.385404+00:00
-- url     : https://prove2.me/theorems/e7017aa4-1873-5f19-ae0f-a8fda5f191e3
-- title:
--   An integral polytope in $\mathbb R^n$ dilated by $c\ge n$ has the IDP
-- statement:
--   Let $P\subseteq\mathbb R^n$ be an integral polytope, i.e. the convex hull of finitely many points of $\mathbb Z^n$ (possibly empty), and let $c\ge n$ be an integer. Then the dilation $c\cdot P$ has the integer decomposition property: for every $k\ge0$, every integer point
--
--   $$x\in k\cdot(c\cdot P)\cap\mathbb Z^n$$
--
--   is a sum $x=x_1+\dots+x_k$ of $k$ integer points $x_1,\dots,x_k\in c\cdot P$.
--
--   This is the classical fact on dilations of lattice polytopes cited as [14] (Cox–Little–Schenck, *Toric Varieties*, Theorem 2.2.12) in Ligthart's proof of Lemma 8: once the polyhedron $N\cdot\{x\ge0:Ax=b\}$ is integral, 'an additional dilation with a factor of $n$ yields the IDP', giving the multiplier $M=n\cdot N$.
--
--   **Formalization Note** Integral polytopes and the IDP are the platform predicates `IntegralPolytope` and `HasIDP`; the dilation factor $c$ is a natural number with $n\le c$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 8: 'Now an additional dilation with a factor of n yields the IDP [14]. Therefore, M = n·N ... suffices.' Reference [14]: D. Cox, J. Little, H. Schenck, Toric Varieties, Theorem 2.2.12 (kP is normal for k >= dim P - 1).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem integral_polytope_dilation_idp {n : ℕ} (P : Set (Fin n → ℝ))
    (hP : IntegralPolytope P) (c : ℕ) (hc : n ≤ c) :
    HasIDP ((c : ℝ) • P) := by
  sorry

end IDPDilation
