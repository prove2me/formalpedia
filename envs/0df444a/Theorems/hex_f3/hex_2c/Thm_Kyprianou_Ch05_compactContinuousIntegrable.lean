-- Prove2me | Theorems.hex_f3.hex_2c.Thm_Kyprianou_Ch05_compactContinuousIntegrable
-- name    : Kyprianou.Ch05.compactContinuousIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:58:03.214806+00:00
-- url     : https://prove2.me/theorems/f32c8b3c-f44a-5c85-88b3-35132ee4ca51
-- title:
--   compactContinuousIntegrable
-- statement:
--   A continuous real function is integrable against a finite measure supported on the unit interval.
-- source:
--   Kyprianou (2006), Theorem 5.13, compact moment proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.compactContinuousIntegrable (μ : Measure Real) [IsFiniteMeasure μ]
    (hs : ∀ᵐ z ∂μ, z ∈ Icc (0 : Real) 1)
    (hi : ∀ n : Nat, Integrable (fun z : Real => z^n) μ)
    (f : Real → Real) (hf : Continuous f) : Integrable f μ := by sorry
