-- Prove2me | Theorems.hex_ef.hex_c2.Thm_GlobalTheory_SnFamNG_hasPt_of_isPt
-- name    : GlobalTheory.SnFamNG.hasPt_of_isPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:58:33.990487+00:00
-- url     : https://prove2.me/theorems/efc2c925-7314-51d8-9624-0fa6354efa1c
-- title:
--   Sn Fam NG: has Pt of is Pt
-- statement:
--   The Sn Fam NG construction uses the has Pt of is Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NongenericRowStatementsOfFamilyStatements.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NongenericRowStatementsOfFamilyStatements.lean#L19-L23

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NongenericRowStatementsOfFamilyStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SnFamNG

theorem GlobalTheory.SnFamNG.hasPt_of_isPt {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
    {νL νB : X.B.I.Ginf → Measure X.B.I.Ginf} {ng : PN.Pts D.host.E D.R.rS → ℝ} {γ : PN.Pts D.host.E D.R.rS}
    (h : PN.IsPt (Y.tO u u') (NOf2 Y u u' νL νB ng) γ) : HasPt Y u u' (Y.tO u u').ngSet γ := by sorry
