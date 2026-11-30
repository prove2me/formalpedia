-- Prove2me | Theorems.hex_ff.hex_3f.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_continuous_blkAt
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.continuous_blkAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:07.145559+00:00
-- url     : https://prove2.me/theorems/ff3f6946-3937-5780-a9a6-08b4bdbc8b7e
-- title:
--   Column Element Gluing: continuous blk At
-- statement:
--   The Column Element Gluing construction uses the continuous blk At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L429-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L429-L430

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
open Glue

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.continuous_blkAt (n N : ℕ) (h : n ≤ N) : Continuous (blkAt k n N h) := by sorry
