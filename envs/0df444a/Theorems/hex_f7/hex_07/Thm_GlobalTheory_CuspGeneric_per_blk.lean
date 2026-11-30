-- Prove2me | Theorems.hex_f7.hex_07.Thm_GlobalTheory_CuspGeneric_per_blk
-- name    : GlobalTheory.CuspGeneric.per_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:15:12.214509+00:00
-- url     : https://prove2.me/theorems/f7070c25-2490-5699-b091-464570783abc
-- title:
--   Cusp Generic: per blk
-- statement:
--   The Cusp Generic construction uses the per blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentBlockColumnIndex.lean#L208-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnipotentBlockColumnIndex.lean#L208-L220

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspGeneric
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {ψ : AddChar (Ad E) ℂ}

theorem GlobalTheory.CuspGeneric.per_blk {r m : ℕ} {f : GA E a → ℂ} (hc : Continuous f)
    (hl : ∀ (c : UnipotentBlockColumnIndex a r m → E) g, f (ratGL E a (blkU c) * g) = f g) (g : GA E a) :
    Per (ratV E (UnipotentBlockColumnIndex a r m)) (fun x => f (blkU x * g)) := by sorry
