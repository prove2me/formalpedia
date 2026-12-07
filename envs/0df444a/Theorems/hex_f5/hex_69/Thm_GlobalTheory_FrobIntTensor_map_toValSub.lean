-- Prove2me | Theorems.hex_f5.hex_69.Thm_GlobalTheory_FrobIntTensor_map_toValSub
-- name    : GlobalTheory.FrobIntTensor.map_toValSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:12.589337+00:00
-- url     : https://prove2.me/theorems/f5699bca-c1e3-52bc-9eb7-eb4a0647e8a4
-- title:
--   Frob Int Tensor: map to Val Sub
-- statement:
--   The Frob Int Tensor construction uses the map to Val Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMul.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMul.lean#L67-L71

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_ea.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittMatrixCoeffMemOfFrobenius
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal Matrix
open GlobalTheory GlobalTheory.FrobIntTensor
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.FrobIntTensor.map_toValSub (x : Ainf l) :
    WittVector.map (valSub l).subtype (WittVector.map (toValSub l) x) = inclW l x := by sorry
