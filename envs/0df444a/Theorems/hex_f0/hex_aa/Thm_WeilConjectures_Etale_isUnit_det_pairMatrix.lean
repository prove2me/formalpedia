-- Prove2me | Theorems.hex_f0.hex_aa.Thm_WeilConjectures_Etale_isUnit_det_pairMatrix
-- name    : WeilConjectures.Etale.isUnit_det_pairMatrix
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:00:16.978481+00:00
-- url     : https://prove2.me/theorems/f0aaae60-6f4a-574d-aa9e-b9f3f7011f46
-- title:
--   The $\ell$-adic matrix of a compatible system of pairings on the torsion of an $\ell$-divisible group, nondegenerate on the left at every level, has unit determinant
-- statement:
--   Let $\ell$ be a prime number, $r$ a natural number, and $A$ an abelian group such that every element of $A$ is divisible by $\ell$ and, for every $\nu$, the $\ell^{\nu+1}$-torsion $A[\ell^{\nu+1}]$ (`Etale.tors`) has $\ell^{r(\nu+1)}$ elements. Let $\beta_\nu\colon A[\ell^{\nu+1}]\times A[\ell^{\nu+1}]\to\mathbb Z/\ell^{\nu+1}$ be a family of biadditive pairings that is compatible with the levels: $\beta_\nu(\ell x,\ell y)$ is the reduction of $\beta_{\nu+1}(x,y)$ for $x,y\in A[\ell^{\nu+2}]$. Suppose that at every level $\nu$ the pairing is nondegenerate on the left: if $\beta_\nu(x,y)=0$ for all $y$, then $x=0$.
--
--   Then the determinant of the matrix `pairMatrix hdiv hcard β hβ`, of size $r$ with entries in $\mathbb Z_\ell$, is a unit.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
set_option autoImplicit false

open scoped BigOperators
open WeilConjectures.Etale
variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))
variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

theorem WeilConjectures.Etale.isUnit_det_pairMatrix
    (hnd : ∀ ν (x : WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))), (∀ y, β ν x y = 0) → x = 0) :
    IsUnit (WeilConjectures.Etale.pairMatrix hdiv hcard β hβ).det := by sorry
