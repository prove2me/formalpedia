-- Prove2me | Theorems.hex_f9.hex_22.Thm_GlobalTheory_CompanionTheory_RgEisUnfold_integrable_of_continuous
-- name    : GlobalTheory.CompanionTheory.RgEisUnfold.integrable_of_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:40.721152+00:00
-- url     : https://prove2.me/theorems/f922015a-52d3-56d4-8cbc-2ba84eff5cc8
-- title:
--   Rg Eis Unfold: integrable of continuous
-- statement:
--   The Rg Eis Unfold construction uses the integrable of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfAverage.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfAverage.lean#L17-L19

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisUnfold
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.CompanionTheory.RgEisUnfold.integrable_of_continuous (μ : Measure K) [IsProbabilityMeasure μ] {F : K → (W →L[ℂ] W)}
    (hF : Continuous F) : Integrable F μ := by sorry
