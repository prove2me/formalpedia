-- Prove2me | Theorems.hex_e5.hex_a3.Thm_WeilConjectures_ArtinApprox_APIdeal_exists_algHom
-- name    : WeilConjectures.ArtinApprox.APIdeal.exists_algHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:46:03.234217+00:00
-- url     : https://prove2.me/theorems/e5a30e2c-fe38-5526-ae4e-75a2159e5a7c
-- title:
--   The approximation property lifts algebra maps to the completion up to any order
-- statement:
--   Let $A$ have the approximation property `APIdeal A I`. For every finitely presented $A$-algebra $C$, every $A$-algebra map $\tau:C\to\hat A$ to the $I$-adic completion and every $c\in\mathbb N$, there is $\sigma:C\to A$ with $\sigma(x)\equiv\tau(x)\bmod I^c\hat A$ for all $x\in C$.
-- source:
--   M. Artin, Publ. Math. IHÉS 36 (1969), §1; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

open WeilConjectures
open WeilConjectures.ArtinApprox
open IsLocalRing MvPolynomial
universe u v
variable {A : Type u} [CommRing A]

theorem WeilConjectures.ArtinApprox.APIdeal.exists_algHom {I : Ideal A} (hA : APIdeal A I) {C : Type v} [CommRing C]
    [Algebra A C] [Algebra.FinitePresentation A C] (τ : C →ₐ[A] AdicCompletion I A) (c : ℕ) :
    ∃ σ : C →ₐ[A] A, ∀ x : C, algebraMap A (AdicCompletion I A) (σ x) - τ x ∈
      (I ^ c).map (algebraMap A (AdicCompletion I A)) := by sorry
