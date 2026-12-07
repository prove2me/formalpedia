-- Prove2me | Theorems.hex_f2.hex_6f.Thm_WeilConjectures_CurveTrace_finsum_negOnePow_telescope
-- name    : WeilConjectures.CurveTrace.finsum_negOnePow_telescope
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:33.127624+00:00
-- url     : https://prove2.me/theorems/f26f5bd0-0a01-5bea-b302-eb1f3220749f
-- title:
--   The alternating sum over $n\in\mathbb Z$ of $u(n-1,n)+u(n,n+1)$ vanishes when $n\mapsto u(n,n+1)$ has finite support
-- statement:
--   Let $M$ be an abelian group and $u\colon\mathbb Z\times\mathbb Z\to M$ a function such that $n\mapsto u(n,n+1)$ has finite support.
--
--   Then $\sum_{n\in\mathbb Z}(-1)^n\bigl(u(n-1,n)+u(n,n+1)\bigr)=0$, the sum being a finite sum `∑ᶠ`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

open CategoryTheory HomologicalComplex
variable {R : Type*} [Ring R]

theorem WeilConjectures.CurveTrace.finsum_negOnePow_telescope {M : Type*} [AddCommGroup M] (u : ℤ → ℤ → M)
    (hu : (fun n ↦ u n (n + 1)).HasFiniteSupport) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • (u (n - 1) n + u n (n + 1)) = 0 := by sorry
