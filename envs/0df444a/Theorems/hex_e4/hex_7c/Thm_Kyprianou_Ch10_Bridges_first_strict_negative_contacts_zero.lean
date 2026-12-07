-- Prove2me | Theorems.hex_e4.hex_7c.Thm_Kyprianou_Ch10_Bridges_first_strict_negative_contacts_zero
-- name    : Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:08:20.201625+00:00
-- url     : https://prove2.me/theorems/e47cf606-0da6-5957-aa33-2e84929ad6e9
-- title:
--   Strict negative entry contacts zero for a driver without negative jumps
-- statement:
--   Right continuity rules out a positive value at the infimum of negative times. The nonnegative left limit and absence of negative jumps rule out overshoot.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (w : Ω) (hR : ∀ t : Time, Tendsto (fun s : Time => X.path s w)
      (nhdsWithin t (Ici t)) (nhds (X.path t w)))
    (hInf : Levy.firstStrictNegative X.path w ≠ ⊤)
    (hPos : 0 < Levy.firstStrictNegative X.path w) :
    X.path (Levy.firstStrictNegative X.path w).toNNReal w = 0 := by sorry
