-- Prove2me | Theorems.hex_f3.hex_d5.Thm_GlobalTheory_LineProj_latV_le_of
-- name    : GlobalTheory.LineProj.latV_le_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:20:00.478652+00:00
-- url     : https://prove2.me/theorems/f3d5f940-3f25-5112-b1e9-993574309966
-- title:
--   Line Proj: lat V le of
-- statement:
--   The Line Proj construction uses the lat V le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineProjectionMemSplitCoreCompletion.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineProjectionMemSplitCoreCompletion.lean#L19-L24

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_40.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineMultipleMemSplitCoreLatticeCompletionIffStatement
import Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAtPlacesSelfDualOfSelfDualStatement
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UpImageIntegralMatrixMemCompletedHomLattice
import Definitions.hex_3d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineProjectionMemSplitCoreCompletion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LineProj
variable {D : D7}

theorem GlobalTheory.LineProj.latV_le_of {S : HSp D} (L : Lat S) {P P' : Pl D → Prop} (h : ∀ w, P w → P' w) :
    GlobalTheory.FinPl.latV S L P ≤ GlobalTheory.FinPl.latV S L P' := by sorry
