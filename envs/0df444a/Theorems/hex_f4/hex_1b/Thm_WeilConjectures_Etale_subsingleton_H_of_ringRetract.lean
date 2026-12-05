-- Prove2me | Theorems.hex_f4.hex_1b.Thm_WeilConjectures_Etale_subsingleton_H_of_ringRetract
-- name    : WeilConjectures.Etale.subsingleton_H_of_ringRetract
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:30.73772+00:00
-- url     : https://prove2.me/theorems/f41bc44f-23ad-525d-b18b-2b6cb406fb75
-- title:
--   Vanishing passes to retracts
-- statement:
--   Let $\chi:R\to S$ and $\lambda:S\to R$ with $\lambda\circ\chi=\mathrm{id}$. If $H^v(\operatorname{Spec}S,\Lambda)$ has at most one element, so does $H^v(\operatorname{Spec}R,\Lambda)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale

theorem WeilConjectures.Etale.subsingleton_H_of_ringRetract {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (lam : S →+* R) (h : ∀ x, lam (χ x) = x) (Λ : Ab.{1}) (v : ℕ)
    (hS : Subsingleton (SmallEtaleCohomology (Spec (.of S)) (const (Spec (.of S)) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec (.of R)) (const (Spec (.of R)) Λ) v) := by sorry
