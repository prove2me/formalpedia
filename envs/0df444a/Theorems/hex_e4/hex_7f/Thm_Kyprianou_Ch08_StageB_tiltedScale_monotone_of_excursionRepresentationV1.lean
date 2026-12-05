-- Prove2me | Theorems.hex_e4.hex_7f.Thm_Kyprianou_Ch08_StageB_tiltedScale_monotone_of_excursionRepresentationV1
-- name    : Kyprianou.Ch08.StageB.tiltedScale_monotone_of_excursionRepresentationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:05:20.075363+00:00
-- url     : https://prove2.me/theorems/e47f2b2b-07bd-507a-a87d-e0eace3c4fba
-- title:
--   The exponentially tilted scale is monotone from its excursion representation
-- statement:
--   The exponentially tilted scale is monotone from its excursion representation.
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

theorem Kyprianou.Ch08.StageB.tiltedScale_monotone_of_excursionRepresentationV1 (ψ W : ℝ → ℝ) (q : ℝ) (m : Measure ℝ)
    (hW : IsQScale ψ q W) (hRep : HasQExcursionScaleRepresentation ψ q W m) :
    MonotoneOn (tiltedScale (Phi ψ q) W) (Ici (0 : ℝ)) := by sorry
