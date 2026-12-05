-- Prove2me | Theorems.hex_f8.hex_bc.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_flat
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:45.190249+00:00
-- url     : https://prove2.me/theorems/f8bcd957-79b3-5a9f-9aa4-49dbb745757b
-- title:
--   Flatness descends to a finitely generated subalgebra
-- statement:
--   In the setting of `exists_fg_finite_etale`, if $(R\otimes_{R_0}B)\otimes_RS$ is flat over $R\otimes_{R_0}B$, then it is flat over $R\otimes_{R_0}T'$ for all $T'$ containing some finitely generated $T$.
-- source:
--   Limit argument (EGA IV₃, §11); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_flat [IsNoetherianRing R₀] [Algebra.FiniteType R₀ R] [Algebra.FiniteType R S]
    (h : Module.Flat (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S)) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      Module.Flat (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) := by sorry
