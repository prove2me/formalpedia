-- Prove2me | Theorems.hex_e2.hex_06.Thm_WeilConjectures_Etale_exists_lift_polynomial
-- name    : WeilConjectures.Etale.exists_lift_polynomial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:33.792231+00:00
-- url     : https://prove2.me/theorems/e2060b5d-a9cf-4f16-8649-214483b0f77d
-- title:
--   Lifting a separable polynomial from a residue field
-- statement:
--   Let $P$ be a prime of $A$, $\iota:\kappa(P)\to\Omega$ compatible with $A\to\Omega$ and $h\in\kappa(P)[X]$ separable. There is $F\in A[X]$ with leading coefficient nonzero in $\Omega$ such that every root $\gamma$ of $\iota(h)$ in $\Omega$ is a root of $F$ with $F'(\gamma)\neq0$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct Polynomial
universe u v
variable {A : Type u} [CommRing A] {Ω : Type v} [Field Ω] [Algebra A Ω]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.exists_lift_polynomial (P : Ideal A) [P.IsPrime]
    (ι : P.ResidueField →+* Ω) (hι : ∀ a, ι (algebraMap A _ a) = algebraMap A Ω a)
    (h : P.ResidueField[X]) (hs : h.Separable) :
    ∃ F : A[X], algebraMap A Ω F.leadingCoeff ≠ 0 ∧
      ∀ γ : Ω, eval γ (h.map ι) = 0 → aeval γ F = 0 ∧ aeval γ (derivative F) ≠ 0 := by sorry
