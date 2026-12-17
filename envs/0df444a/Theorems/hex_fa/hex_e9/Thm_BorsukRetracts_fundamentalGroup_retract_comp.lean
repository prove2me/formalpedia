-- Prove2me | Theorems.hex_fa.hex_e9.Thm_BorsukRetracts_fundamentalGroup_retract_comp
-- name    : BorsukRetracts.fundamentalGroup_retract_comp
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:58:54.210905+00:00
-- url     : https://prove2.me/theorems/fae9438d-4a9c-5d8a-a84c-735371f8e649
-- title:
--   Fundamental group splitting under retractions
-- statement:
--   If $i : C(Y, X)$ and $r : C(X, Y)$ satisfy $r \circ i = \mathrm{id}_Y$, then for every basepoint $y \in Y$, the induced homomorphism $\pi_1(Y, y) \to \pi_1(X, i(y)) \to \pi_1(Y, y)$ is the identity.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter II.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

namespace BorsukRetracts
theorem fundamentalGroup_retract_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(Y, X)) (r : C(X, Y)) (h : ∀ y, r (i y) = y) (y : Y) :
    (FundamentalGroup.mapOfEq r (h y)).comp (FundamentalGroup.map i y) = MonoidHom.id _ := by
  sorry
end BorsukRetracts
