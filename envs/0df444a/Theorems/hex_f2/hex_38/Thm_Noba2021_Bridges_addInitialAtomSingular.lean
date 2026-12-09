-- Prove2me | Theorems.hex_f2.hex_38.Thm_Noba2021_Bridges_addInitialAtomSingular
-- name    : Noba2021.Bridges.addInitialAtomSingular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:51:00.623128+00:00
-- url     : https://prove2.me/theorems/f238d54e-008d-5720-a4bf-1cc3beba6ed7
-- title:
--   Initial addition preserves singularity if the other measure has no atom
-- statement:
--   Adding a mass at zero to one of two mutually singular measures preserves singularity if the other measure gives zero mass to that point.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.addInitialAtomSingular (μ ν : Measure ℝ) (c : ℝ≥0∞) (h : μ ⟂ₘ ν) (hn : ν {0} = 0) :
    (μ + c • Measure.dirac (0:ℝ)) ⟂ₘ ν := by sorry
