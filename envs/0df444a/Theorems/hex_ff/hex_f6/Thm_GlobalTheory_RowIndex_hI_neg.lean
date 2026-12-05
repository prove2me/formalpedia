-- Prove2me | Theorems.hex_ff.hex_f6.Thm_GlobalTheory_RowIndex_hI_neg
-- name    : GlobalTheory.RowIndex.hI_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:43:10.121401+00:00
-- url     : https://prove2.me/theorems/fff66913-bd40-5028-bb09-1eb92fe2963b
-- title:
--   Row Index: h I neg
-- statement:
--   The Row Index construction uses the h I neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L152-L153

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}

theorem GlobalTheory.RowIndex.hI_neg (x y : I.Lf) : hI (-x) y = -hI x y := by sorry
