-- Prove2me | Theorems.hex_f9.hex_4c.Thm_WeilConjectures_ArtinApprox_Sep_linearIndependent_pow_residueField_of_ker
-- name    : WeilConjectures.ArtinApprox.Sep.linearIndependent_pow_residueField_of_ker
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:18.284224+00:00
-- url     : https://prove2.me/theorems/f94c6a5f-8298-5af3-9b5c-5e93a7440693
-- title:
--   $p$-th powers preserve linear independence in a residue field
-- statement:
--   Let $\psi:P\to D$ be a $K$-algebra map to a domain such that $p$-th powers of $K$-linearly independent elements of $D$ are linearly independent. Then the same holds in the residue field of $P$ at $\ker\psi$.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Remark 2.7 ii), p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_a1.Def_WeilConjectures_ArtinApprox_SepSmooth

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Sep
open IsLocalRing MvPolynomial
universe u v
variable {K : Type*} [Field K] {P : Type*} [CommRing P] [Algebra K P]
  {D : Type*} [CommRing D] [IsDomain D] [Algebra K D] (ψ : P →ₐ[K] D)
attribute [local instance] isPrime_ker_algHom

theorem WeilConjectures.ArtinApprox.Sep.linearIndependent_pow_residueField_of_ker (p : ℕ)
    (hD : ∀ (n : ℕ) (a : Fin n → D), LinearIndependent K a → LinearIndependent K fun i ↦ a i ^ p)
    {n : ℕ} (z : Fin n → ResidueField (Localization.AtPrime (RingHom.ker ψ)))
    (hz : LinearIndependent K z) : LinearIndependent K fun i ↦ z i ^ p := by sorry
