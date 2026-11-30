-- Prove2me | Theorems.hex_f7.hex_af.Thm_GlobalTheory_Up_DivUpPf_smoothWt_contDiffOn
-- name    : GlobalTheory.Up.DivUpPf.smoothWt_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:58.661132+00:00
-- url     : https://prove2.me/theorems/f7af4eac-2060-5837-93c3-f37628cddc9e
-- title:
--   Div Up Pf: smooth Wt cont Diff On
-- statement:
--   The Div Up Pf construction uses the smooth Wt cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SmoothWtContDiffOn.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SmoothWtContDiffOn.lean#L58-L62

import Mathlib
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_b9.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustGPf
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SmoothWtContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.DivUpPf
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}

theorem GlobalTheory.Up.DivUpPf.smoothWt_contDiffOn (Xa : ArchInM X) (x0 : Frame X.Ψ r) (bb : ℝ) :
    ContDiffOn ℝ ∞ (smoothWt Xa x0 bb) (OmF X x0) := by sorry
