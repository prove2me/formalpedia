-- Prove2me | Theorems.hex_dd.hex_70.Thm_Kyprianou_Ch05_creepingLaplaceBalanceCancelV1
-- name    : Kyprianou.Ch05.creepingLaplaceBalanceCancelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:03:39.547444+00:00
-- url     : https://prove2.me/theorems/dd70fd68-5835-4385-8901-9b4f80715a18
-- title:
--   creepingLaplaceBalanceCancelV1
-- statement:
--   Cancel the finite jump and killing terms in the Laplace mass balance using the triplet algebra.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingLaplaceBalanceCancelV1
    (C : ENNReal) (eta d θ p : ℝ) (he : 0 ≤ eta) (hd : 0 ≤ d)
    (ht : 0 < θ) (hp : 0 < p) (hj : 0 ≤ (p-eta-d*θ)/θ)
    (h : C + ((ENNReal.ofReal p)⁻¹ * ENNReal.ofReal ((p-eta-d*θ)/θ) +
      ENNReal.ofReal eta * (ENNReal.ofReal (1/θ) * (ENNReal.ofReal p)⁻¹)) =
      ENNReal.ofReal (1/θ)) :
    C = ENNReal.ofReal d * (ENNReal.ofReal p)⁻¹ := by sorry
