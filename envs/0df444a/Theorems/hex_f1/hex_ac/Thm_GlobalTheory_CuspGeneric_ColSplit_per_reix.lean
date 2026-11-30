-- Prove2me | Theorems.hex_f1.hex_ac.Thm_GlobalTheory_CuspGeneric_ColSplit_per_reix
-- name    : GlobalTheory.CuspGeneric.ColSplit.per_reix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:10.391134+00:00
-- url     : https://prove2.me/theorems/f1ac105b-38c5-5e96-ab0d-8a8f27dab3b7
-- title:
--   Col Split: per reix
-- statement:
--   The Col Split construction uses the per reix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageUnipotentBlockColumnTransformEqZe.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageUnipotentBlockColumnTransformEqZe.lean#L44-L48

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_42.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousQuotientAveragePeriodicFamilyStatement
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageSumIndexFubiniStatement
import Definitions.hex_ca.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAdelicRationalPointsCommStatement
import Definitions.hex_7a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PosMApplyNeZero
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.ColSplit
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CuspGeneric.ColSplit.per_reix {ι κ : Type} (τ : κ ≃ ι) {Φ : (ι → Ad E) → ℂ} (h : Per (ratV E ι) Φ) :
    Per (ratV E κ) (fun w => Φ (w ∘ τ.symm)) := by sorry
