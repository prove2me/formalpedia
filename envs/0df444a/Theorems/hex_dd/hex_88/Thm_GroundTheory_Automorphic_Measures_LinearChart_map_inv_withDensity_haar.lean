-- Prove2me | Theorems.hex_dd.hex_88.Thm_GroundTheory_Automorphic_Measures_LinearChart_map_inv_withDensity_haar
-- name    : GroundTheory.Automorphic.Measures.LinearChart.map_inv_withDensity_haar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:10:29.984845+00:00
-- url     : https://prove2.me/theorems/dd8889c0-eff6-4cf7-82af-00dd59b87e12
-- title:
--   Linear Chart: map inv with Density haar
-- statement:
--   The Linear Chart construction uses the map inv with Density haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedInv.lean#L55-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedInv.lean#L55-L121

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Measures
open GroundTheory.Automorphic.Measures.LinearChart
open MeasureTheory Measure Set
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (C : LinearChart F ι G) (μ₀ : Measure (ι → F)) [μ₀.IsAddHaarMeasure]
variable [SecondCountableTopology G]

theorem GroundTheory.Automorphic.Measures.LinearChart.map_inv_withDensity_haar :
    map (·⁻¹) ((C.haar μ₀).withDensity fun x => (modularCharacter x : ℝ≥0∞)) = C.haar μ₀ := by sorry
