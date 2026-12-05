-- Prove2me | Theorems.hex_e6.hex_ab.Thm_Kyprianou_Ch08_StageB_unrestrictedPotentialDensity_nonnegativeV1
-- name    : Kyprianou.Ch08.StageB.unrestrictedPotentialDensity_nonnegativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:05:11.720753+00:00
-- url     : https://prove2.me/theorems/e6abc09d-e373-5461-a752-f7ff2c5cc742
-- title:
--   The unrestricted scale potential density is nonnegative from a monotone tilt
-- statement:
--   The unrestricted scale potential density is nonnegative from a monotone tilt.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.unrestrictedPotentialDensity_nonnegativeV1 (ψ W : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hW : IsQScale ψ q W)
    (hRoot : ∀ p ≥ 0, IsScaleTransformDomainBridge ψ p)
    (hPhi : DifferentiableAt ℝ (Phi ψ) q)
    (hMono : MonotoneOn (tiltedScale (Phi ψ q) W) (Ici (0 : ℝ))) :
    ∀ z : ℝ, 0 ≤ unrestrictedPotentialDensity ψ q W z := by sorry
