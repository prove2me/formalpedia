-- Prove2me | Theorems.hex_e3.hex_c0.Thm_Scott1980_Neighborhood_Exercise824_fixedDomain_aStar_bStar_iso
-- name    : Scott1980.Neighborhood.Exercise824.fixedDomain_aStar_bStar_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:27:19.576551+00:00
-- url     : https://prove2.me/theorems/e3c0811c-43cc-5537-9cae-7d6770bf9bf4
-- title:
--   Exercise824: fixed Domain a Star b Star iso
-- statement:
--   **Exercise 8.24, Claim 2 (the domain equations).** Given any correspondences `S, T` (bundling,
--   for each pair of maps, a type and a domain over it) with `Fix(binOp s a b) ≅ S(a,b)` and
--   `Fix(binOp t a b) ≅ T(a,b)` for every pair of finitary projections `a, b` (Scott's hypotheses
--   `D_{s(a,b)} ≅ S(D_a,D_b)`, `D_{t(a,b)} ≅ T(D_a,D_b)`), substituting the *exact* simultaneous fixed
--   point `a := aStar s t`, `b := bStar s t` and using `binOp_aStar_bStar_left/right` gives
--   `Fix(aStar s t) ≅ S(aStar s t, bStar s t)` and `Fix(bStar s t) ≅ T(aStar s t, bStar s t)`
--   unconditionally — Scott's `D ≅ S(D,E)`, `E ≅ T(D,E)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L361-L376
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L361-L376

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.fixedDomain_aStar_bStar_iso (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b))
    (S T : ApproximableMap E E → ApproximableMap E E → Σ β : Type, NeighborhoodSystem β)
    (hS : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      Nonempty (Fix (binOp s a b) ≃o (S a b).2.Element))
    (hT : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      Nonempty (Fix (binOp t a b) ≃o (T a b).2.Element)) :
    Nonempty (Fix (aStar s t) ≃o (S (aStar s t) (bStar s t)).2.Element) ∧
      Nonempty (Fix (bStar s t) ≃o (T (aStar s t) (bStar s t)).2.Element) := by sorry
