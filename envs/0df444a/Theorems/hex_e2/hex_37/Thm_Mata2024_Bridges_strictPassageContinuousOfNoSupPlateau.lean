-- Prove2me | Theorems.hex_e2.hex_37.Thm_Mata2024_Bridges_strictPassageContinuousOfNoSupPlateau
-- name    : Mata2024.Bridges.strictPassageContinuousOfNoSupPlateau
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:59:06.580829+00:00
-- url     : https://prove2.me/theorems/e237731d-fb41-5c70-92bb-44cc52abd76e
-- title:
--   StrictPassageContinuousOfNoSupPlateau
-- statement:
--   A discontinuity of strict passage in its positive level would force a maximum plateau.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.strictPassageContinuousOfNoSupPlateau (p : ℝ≥0→ℝ) (hp : IsCadlag p) (h0 : p 0=0) (a : ℝ) (ha : 0<a)
    (h : ¬∃ u v : ℝ≥0,u<v ∧ ∀ t∈Ioo u v,LevyExtrema.SBA.runSup p t=a) :
    @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove (fun t (_ : Unit) => p t) b ()) a := by sorry
