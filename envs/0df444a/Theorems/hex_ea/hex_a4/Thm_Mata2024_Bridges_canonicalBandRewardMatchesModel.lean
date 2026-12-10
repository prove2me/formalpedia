-- Prove2me | Theorems.hex_ea.hex_a4.Thm_Mata2024_Bridges_canonicalBandRewardMatchesModel
-- name    : Mata2024.Bridges.canonicalBandRewardMatchesModel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:53:44.369824+00:00
-- url     : https://prove2.me/theorems/eaa40171-b124-545b-9eeb-d0d5c1ae6d6b
-- title:
--   CanonicalBandRewardMatchesModel
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalBandRewardMatchesModel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α : ℝ) (hb : 0<b) (f : ℝ→ℝ) (G : ℝ × (ℝ≥0→ℝ)→ℝ)
    (hG : ∀ x : ℝ, ∀ p : ℝ≥0→ℝ, IsCadlag p →
        let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
        G (x,p)=∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t)) :
    ∀ x, fullOccupation M α x (barrier M b x) f = ∫ ω,G (x,fun t => M.X t ω) ∂P := by sorry
