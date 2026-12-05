-- Prove2me | Theorems.hex_f7.hex_5e.Thm_WeilConjectures_HigherDirectImage_Curve_exists_normal_local_dominating
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_normal_local_dominating
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:38.396537+00:00
-- url     : https://prove2.me/theorems/f75e0e5d-c6b7-52a7-a7e9-24ebece68b7d
-- title:
--   Integrally closed local domains dominating a local ring
-- statement:
--   Let $O$ be a local ring and $\rho:O\to L$ a map to a field such that $L$ is algebraic over the image. There is an integrally closed local domain $B$ with a local map $O\to B$ and an embedding into $L$ compatible with $\rho$.
-- source:
--   Standard (valuation rings dominate local rings; e.g. Atiyah–Macdonald, Ch. 5); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IsLocalRing

theorem WeilConjectures.HigherDirectImage.Curve.exists_normal_local_dominating {O : Type} [CommRing O] [IsLocalRing O]
    {L : Type} [Field L] (ρ : O →+* L)
    (halg : ∀ x : L, ∃ q : Polynomial O, q.map ρ ≠ 0 ∧ (q.map ρ).eval x = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : IsLocalRing B)
      (_ : Algebra O B) (_ : Algebra B L) (_ : IsFractionRing B L),
      IsLocalHom (algebraMap O B) ∧ (algebraMap B L).comp (algebraMap O B) = ρ ∧
      ∃ ψ : IsLocalRing.ResidueField B →+* AlgebraicClosure (IsLocalRing.ResidueField O),
        ψ.comp ((IsLocalRing.residue B).comp (algebraMap O B)) =
          (algebraMap _ _).comp (IsLocalRing.residue O) := by sorry
