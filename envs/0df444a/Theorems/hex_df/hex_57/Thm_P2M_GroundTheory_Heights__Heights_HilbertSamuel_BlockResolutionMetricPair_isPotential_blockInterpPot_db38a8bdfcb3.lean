-- Prove2me | Theorems.hex_df.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_isPotential_blockInterpPot_db38a8bdfcb3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_isPotential_blockInterpPot_db38a8bdfcb3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:18.391464+00:00
-- url     : https://prove2.me/theorems/df571c2a-a738-56d4-b314-41bfba72215c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Metric Pair is Potential block Interp Pot db38a8bdfcb3: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Metric P
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Metric Pair is Potential block Interp Pot db38a8bdfcb3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Metric Pair is Potential block Interp Pot db38a8bdfcb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionMetricPair.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionMetricPair.lean#L167-L176

import Mathlib
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_0e.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStA
import Definitions.hex_3d.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionMetricPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionMetricPair
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_isPotential_blockInterpPot_db38a8bdfcb3 {A' : HermLine ι} (hA' : IsSmoothHerm A') (t : ℝ) :
    IsPotential d.R.A (blockInterpPot d d.A A' t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionMetricPair».«isPotential_blockInterpPot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionMetricPair_isPotential_blockInterpPot_db38a8bdfcb3
