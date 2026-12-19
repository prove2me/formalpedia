-- Prove2me | Theorems.hex_f4.hex_19.Thm_KrennGu_StrongRigidity_isolated_endpoint_matching_unique
-- name    : KrennGu.StrongRigidity.isolated_endpoint_matching_unique
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:35:53.346244+00:00
-- url     : https://prove2.me/theorems/f419742c-70c7-59bb-b539-3b4b2e583f87
-- title:
--   Uniqueness of a supported matching with isolated endpoints
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   For this statement no matching equation is assumed, and $F$ may be any type with a zero element. Fix a vertex colouring $\iota$ and a map $M:V\to V$. Suppose that for every $u$, either every nonzero weight at $u$ with endpoint colour $\iota(u)$ lies on the edge $uM(u)$, or every nonzero weight at $M(u)$ with endpoint colour $\iota(M(u))$ lies on the edge $M(u)u$. If $K$ is a fixed-point-free involution with $W_{uK(u)}^{\iota(u)\iota(K(u))}\ne0$ for every $u$, then
--
--   $$K=M .$$
--
--   It shows that at most one perfect matching can contribute to the corresponding amplitude.
-- source:
--   Krenn--Gu formalization notes (November 2026), work_d_n_sub_2/lean_structural, IsolatedMatching. Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_72.hex_ce.Def_KrennGu_StrongRigidity

open KrennGu KrennGu.StrongRigidity
set_option autoImplicit false

theorem KrennGu.StrongRigidity.isolated_endpoint_matching_unique {F : Type*} [Zero F] {N D : ℕ}
    (W : WeightsN N D F) (ι : Fin N → Fin D)
    (M K : Fin N → Fin N)
    (hKinv : Function.Involutive K) (hKne : ∀ u, K u ≠ u)
    (hKsupport : ∀ u, W (mkEdge u (K u) (ι u) (ι (K u))) ≠ 0)
    (hiso : ∀ u,
      EndpointRowIsolated W u (ι u) (M u) ∨
      EndpointRowIsolated W (M u) (ι (M u)) u) : K = M := by sorry
