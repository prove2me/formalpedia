-- Prove2me | Theorems.hex_f3.hex_7f.Thm_GlobalTheory_MemLoc_RingsModel_isField_of_isStd
-- name    : GlobalTheory.MemLoc.RingsModel.isField_of_isStd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:16:33.652874+00:00
-- url     : https://prove2.me/theorems/f37ffeb0-1a51-55d9-b9a1-730acde9c40e
-- title:
--   Rings Model: is Field of is Std
-- statement:
--   The Rings Model construction uses the is Field of is Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IotaInjOfTensorInj.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IotaInjOfTensorInj.lean#L84-L86

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.RingsModel
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {T : LocTied l P AI} {C : Core l}

theorem GlobalTheory.MemLoc.RingsModel.isField_of_isStd (h : GlobalTheory.Per.IsStd P AI) : IsField P.R.BdR := by sorry
