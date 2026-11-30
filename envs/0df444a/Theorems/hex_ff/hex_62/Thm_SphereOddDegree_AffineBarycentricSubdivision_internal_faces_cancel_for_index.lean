-- Prove2me | Theorems.hex_ff.hex_62.Thm_SphereOddDegree_AffineBarycentricSubdivision_internal_faces_cancel_for_index
-- name    : SphereOddDegree.AffineBarycentricSubdivision.internal_faces_cancel_for_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:36:13.255671+00:00
-- url     : https://prove2.me/theorems/ff62adfc-0b76-5046-b472-8541cb818b70
-- title:
--   Affine Barycentric Subdivision: internal faces cancel for index
-- statement:
--   Internal barycentric boundary faces cancel for each fixed internal face index.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L66-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L66-L71

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.internal_faces_cancel_for_index
    {α M : Type} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (ι : α → α) (hιι : Function.Involutive ι) (hneq : ∀ a, ι a ≠ a)
    (T : α → M) (hT : ∀ a, T (ι a) = - T a) :
    (∑ a : α, T a) = 0 := by sorry
