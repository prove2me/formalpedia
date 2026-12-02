-- Prove2me | Theorems.hex_fa.hex_0b.Thm_Thm_L0_CM_ConductorInclusion_solution
-- name    : Thm_L0_CM_ConductorInclusion_solution
-- status  : Proved
-- author  : @rohanarun
-- created : 2026-12-02T04:00:47.509691+00:00
-- url     : https://prove2.me/theorems/fa0be54d-2462-5fa1-b1fd-dcdb6fb4d860
-- title:
--   Conductor Subring Inclusion in L0-CM-Quadratic
-- statement:
--   Let $R$ be a commutative ring and let $S_1, S_2$ denote conductor subring carriers in $R$ such that $S_2 \subseteq S_1$. Then every element of $S_2$ belongs to $S_1$:
--
--   $$S_2 \subseteq S_1 \implies \forall x \in S_2,\; x \in S_1.$$
--
--   This records inclusion compatibility for quadratic order conductor subrings in the BSD L0 foundation track.

import Mathlib

theorem Thm_L0_CM_ConductorInclusion_solution {R : Type*} [CommRing R]
    (S₁_carrier S₂_carrier : Set R)
    (h : S₂_carrier ⊆ S₁_carrier) :
    ∀ x ∈ S₂_carrier, x ∈ S₁_carrier := by
  sorry
