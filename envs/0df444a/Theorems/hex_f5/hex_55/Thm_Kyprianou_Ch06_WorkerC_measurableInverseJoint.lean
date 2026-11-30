-- Prove2me | Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
-- name    : Kyprianou.Ch06.WorkerC.measurableInverseJoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:36:27.987818+00:00
-- url     : https://prove2.me/theorems/f55525e6-42c8-5474-b19e-065b7cc8fdb6
-- title:
--   Jointly measurable dense-time inverse of a monotone clock
-- statement:
--   A coordinate-measurable clock has a jointly measurable strict inverse proxy in the level and sample point, agreeing with the exact inverse on every monotone clock path.
-- source:
--   Kyprianou Chapter 6 inverse local time

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A countable dense-time strict inverse is jointly measurable in its
level and sample point, and exact on every monotone clock path. -/

theorem Kyprianou.Ch06.WorkerC.measurableInverseJoint {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (hL : ∀ t, Measurable (L t)) :
    ∃ G : NNReal × Omega → WithTop NNReal, Measurable G ∧
      ∀ w, Monotone (fun t => L t w) → ∀ r, G (r,w) = inverseLocalTime L r w := by
  sorry
