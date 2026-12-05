-- Prove2me | Theorems.hex_f3.hex_8c.Thm_WeilConjectures_Etale_isFractionRing_of_adjoin_eq_top
-- name    : WeilConjectures.Etale.isFractionRing_of_adjoin_eq_top
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:30.206892+00:00
-- url     : https://prove2.me/theorems/f38c7cd9-5805-53f9-b2a2-0fb4f96aff52
-- title:
--   A subring containing generators has the extension as fraction field
-- statement:
--   Let $O$ be a domain with fraction field $K$, $F_2=K((w_k)_k)$, and $E\subseteq F_2$ a subring containing $O$ and all $w_k$. Every element of $F_2$ is a quotient of two elements of $E$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial

theorem WeilConjectures.Etale.isFractionRing_of_adjoin_eq_top {O K F₂ : Type} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] [Field F₂] [Algebra O F₂] [Algebra K F₂]
    [IsScalarTower O K F₂] {κ : Type} (w : κ → F₂) (hgen : Algebra.adjoin K (Set.range w) = ⊤)
    (E : Subring F₂) (hO : ∀ x : O, algebraMap O F₂ x ∈ E) (hw : ∀ k, w k ∈ E) :
    ∀ z : F₂, ∃ x ∈ E, ∃ y ∈ E, z = x / y := by sorry
