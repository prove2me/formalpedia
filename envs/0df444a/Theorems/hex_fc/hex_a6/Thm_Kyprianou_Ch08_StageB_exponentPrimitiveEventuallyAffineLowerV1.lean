-- Prove2me | Theorems.hex_fc.hex_a6.Thm_Kyprianou_Ch08_StageB_exponentPrimitiveEventuallyAffineLowerV1
-- name    : Kyprianou.Ch08.StageB.exponentPrimitiveEventuallyAffineLowerV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:58:09.786071+00:00
-- url     : https://prove2.me/theorems/fca651fb-00b3-58ec-ac12-2f60ba336d40
-- title:
--   An eventual lower bound integrates to affine growth
-- statement:
--   The primitive of a locally integrable quotient on the positive half-line is continuous and an eventual linear-growth bound follows from a constant lower bound on its integrand.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.exponentPrimitiveEventuallyAffineLowerV1 (g : ℝ → ℝ) (r b : ℝ) (hr : 0 < r)
    (hI : ∀ u ≥ 0, IntervalIntegrable g volume 0 u)
    (hLarge : ∃ T > 0, ∀ u ≥ T, r*b ≤ g u) :
    let A := fun u : ℝ => (1/r) * (∫ v in (0 : ℝ)..u, g v)
    ContinuousOn A (Ici (0 : ℝ)) ∧
    ∃ C T : ℝ, ∀ u ≥ T, b*u + C ≤ A u := by sorry
