-- Prove2me | Theorems.hex_f3.hex_17.Thm_KrennGu_StrongRigidity_solution_has_bounded_active_pure_incidences
-- name    : KrennGu.StrongRigidity.solution_has_bounded_active_pure_incidences
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:35:06.427771+00:00
-- url     : https://prove2.me/theorems/f3175ff9-8b7f-5080-aca0-1e41847ea0e1
-- title:
--   A bound on active pure incidences at $D=N-2$
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Here $D=N-2$. Local data at a vertex $u$ consist of its locked neighbours $v_c(u)$, its remaining neighbour $w(u)$ and an active set $S(u)$ with $|S(u)|\le2$, satisfying the six properties of strengthened pure-edge rigidity. An edge is pure of colour $c$ if its only nonzero weight is the one with both endpoint colours $c$.
--
--   Let $F$ be an infinite field, $N\ge6$, and let $W$ solve $\mathcal E(N,N-2)$. Then local data can be chosen at every vertex so that
--
--   $$\#\{(u,c):|S(u)|=2,\ c\in S(u),\ uv_c(u)\text{ pure of colour }c\}\ \le\ 2\,\#\{u:|S(u)|\le1\}.$$
--
--   This bounds the pure edges at two-active vertices by the number of low-active vertices.
-- source:
--   Krenn--Gu formalization notes (November 2026), work_d_n_sub_2/lean_structural, ActivePureCounting. Equation system as in arXiv:2611.26300.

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

theorem KrennGu.StrongRigidity.solution_has_bounded_active_pure_incidences {F : Type*} [Field F] {N : ℕ} [Infinite F]
    (hN : 6 ≤ N) (W : WeightsN N (N - 2) F)
    (hW : EqSystemN N (N - 2) W) :
    ∃ data : ∀ u : Fin N, LocalData W u,
      (activePureIncidences W data).card ≤ 2 * (lowActiveVertices data).card := by sorry
