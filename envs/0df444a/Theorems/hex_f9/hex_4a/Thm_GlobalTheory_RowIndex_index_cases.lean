-- Prove2me | Theorems.hex_f9.hex_4a.Thm_GlobalTheory_RowIndex_index_cases
-- name    : GlobalTheory.RowIndex.index_cases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:03:10.793678+00:00
-- url     : https://prove2.me/theorems/f94acf2a-f682-5532-953f-6e409fcac6a2
-- title:
--   Row Index: index cases
-- statement:
--   The Row Index construction uses the index cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L35-L44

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

theorem GlobalTheory.RowIndex.index_cases {N k s : ℕ} (hN : N = s + k + 1 + s) (j : Fin N) :
    (∃ a : Fin s, j.1 = a.1) ∨ (∃ a : Fin k, j.1 = s + a.1) ∨ j.1 = s + k ∨ ∃ a : Fin s, j.1 + a.1 + 1 = N := by sorry
