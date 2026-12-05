-- Prove2me | Theorems.hex_ec.hex_dd.Thm_WeilConjectures_PoincareDuality_dualAt_const_of_lam
-- name    : WeilConjectures.PoincareDuality.dualAt_const_of_lam
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:51.601876+00:00
-- url     : https://prove2.me/theorems/ecdd0085-c213-5290-891d-ad40b4fcd700
-- title:
--   Duality for constant coefficients from duality for Λ_ν
-- statement:
--   `dualMap F r s` is the pairing map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$ for $r+s=2d$, built from the trace. If `dualMap` is bijective for all constant sheaves $\Lambda_\nu$ in degrees $(r,s)$, it is bijective for every finite constant sheaf killed by a power of $\ell$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.dualAt_const_of_lam {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ) (s : ℕ)
    (hLam : ∀ ν, ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)) r s h))
    (A : Ab.{1}) [Finite (ToType A)] {N : ℕ} (hA : (ℓ ^ N) • 𝟙 A = 0) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr (const (openCompl i).toScheme A) r s h) := by sorry
