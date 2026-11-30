-- Prove2me | Theorems.hex_de.hex_69.Thm_SphereOddDegree_AffineBarycentricSubdivision_finite_sum_cancel_of_fixedPointFree_involution
-- name    : SphereOddDegree.AffineBarycentricSubdivision.finite_sum_cancel_of_fixedPointFree_involution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:35:51.59953+00:00
-- url     : https://prove2.me/theorems/de696ec0-4e50-5f61-b09e-db5c1f6186e6
-- title:
--   Affine Barycentric Subdivision: finite sum cancel of fixed Point Free involution
-- statement:
--   A fixed-point-free involution cancellation principle for finite sums.
--
--   In the barycentric subdivision proof, `α` is `Equiv.Perm (Fin (n+2))`,
--   `ι π = (swap i i+1).trans π`, and `f π` is the corresponding internal face term.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L35-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L35-L63

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.finite_sum_cancel_of_fixedPointFree_involution
    {α M : Type} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (ι : α → α) (hιι : Function.Involutive ι) (hneq : ∀ a, ι a ≠ a)
    (f : α → M) (hpair : ∀ a, f (ι a) = - f a) :
    (∑ a : α, f a) = 0 := by sorry
