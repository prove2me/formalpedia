-- Prove2me | Theorems.hex_fc.hex_af.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_add__df10bcbd0117
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_add__df10bcbd0117
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:42:30.223276+00:00
-- url     : https://prove2.me/theorems/fcaf37df-8b2c-556c-9687-8485b77da397
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El add  df10bcbd0117: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El add  df10bcbd0117
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El add  df10bcbd0117 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El add  df10bcbd0117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L75-L77

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_add__df10bcbd0117 {m N : ℕ} (h : m + 2 ≤ N) (x y : Fin (m + 1) → k) :
    colEl k m N h (x + y) = colEl k m N h x * colEl k m N h y := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«colEl_add'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_add__df10bcbd0117
