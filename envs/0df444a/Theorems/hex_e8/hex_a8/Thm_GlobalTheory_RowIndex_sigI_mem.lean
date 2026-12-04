-- Prove2me | Theorems.hex_e8.hex_a8.Thm_GlobalTheory_RowIndex_sigI_mem
-- name    : GlobalTheory.RowIndex.sigI_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:24:52.969629+00:00
-- url     : https://prove2.me/theorems/e8a8bac6-ceeb-53b7-9fff-17e8049ee96b
-- title:
--   Row Index: sig I mem
-- statement:
--   The Row Index construction uses the sig I mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L146-L150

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

theorem GlobalTheory.RowIndex.sigI_mem {m : ℕ} {a : IntAf I.F I.E} (h : a ∈ Ideal.span {(m : IntAf I.F I.E)}) :
    sigI I a ∈ Ideal.span {(m : IntAf I.F I.E)} := by sorry
