-- Prove2me | Theorems.hex_dd.hex_d9.Thm_WeilConjectures_PoincareDuality_card_hom_le_of_killed
-- name    : WeilConjectures.PoincareDuality.card_hom_le_of_killed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:19.895727+00:00
-- url     : https://prove2.me/theorems/ddd9b1d8-e716-5910-9633-f2388a27cf14
-- title:
--   Homomorphisms of a finite torsion group to the coefficients
-- statement:
--   A finite abelian group $A$ killed by $\ell^{\nu+1}$ has at most $|A|$ homomorphisms to $\mathbb Q_\ell/\mathbb Z_\ell$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.card_hom_le_of_killed (K : Type) [Field K] [IsAlgClosed K]
    {A : Type*} [AddCommGroup A] [Finite A] (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)
    (hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0) (hA : ∀ a : A, ℓ ^ (ν + 1) • a = 0) :
    Nat.card (A →+ QlZl ℓ) ≤ Nat.card A := by sorry
