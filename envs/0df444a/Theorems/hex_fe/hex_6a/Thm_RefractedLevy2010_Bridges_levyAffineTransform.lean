-- Prove2me | Theorems.hex_fe.hex_6a.Thm_RefractedLevy2010_Bridges_levyAffineTransform
-- name    : RefractedLevy2010.Bridges.levyAffineTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:53.616808+00:00
-- url     : https://prove2.me/theorems/fe6ab5de-43c5-5fb8-9826-f250085a7d32
-- title:
--   Affine deterministic drift and scaling preserve true Lévy increments and paths
-- statement:
--   Affine deterministic drift and scaling preserve true Lévy increments and paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyAffineTransform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P) (a c : ℝ) :
    IsLevyProcess (fun t ω => a*X t ω+c*(t:ℝ)) P  := by sorry
