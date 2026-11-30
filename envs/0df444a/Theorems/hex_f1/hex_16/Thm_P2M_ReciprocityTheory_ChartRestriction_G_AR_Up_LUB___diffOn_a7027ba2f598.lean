-- Prove2me | Theorems.hex_f1.hex_16.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB___diffOn_a7027ba2f598
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB___diffOn_a7027ba2f598
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:05:22.69862+00:00
-- url     : https://prove2.me/theorems/f11653e5-713f-4f2f-a871-82b1070f0c96
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up LUB   diff On a7027ba2f598: P2 M Reciprocity Theory Chart Restriction G AR Up LUB   diff On a7027ba2f598
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up LUB   diff On a7027ba2f598 construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up LUB   diff On a7027ba2f598 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/LocalUnfoldPfB.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/LocalUnfoldPfB.lean#L25-L26

import Definitions.hex_6d.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldPfA
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_c2.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.LUB
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal ContDiff
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
  {x1' : Frame X.Ψ r} (b1 : Frame X.Ψ r) (D : ExtFPf.LUData X x1')

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB___diffOn_a7027ba2f598 : DifferentiableOn ℂ (Φ X b1 D) (Uc X b1 D) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«LUB».«Φ_diffOn» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_LUB___diffOn_a7027ba2f598
