-- Prove2me | Theorems.hex_e4.hex_de.Thm_GlobalTheory_CuspGeneric_ColSplit_dot_col
-- name    : GlobalTheory.CuspGeneric.ColSplit.dot_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:08:01.356642+00:00
-- url     : https://prove2.me/theorems/e4de096a-782d-4f7f-99f0-07e8ba9114e5
-- title:
--   Col Split: dot col
-- statement:
--   The Col Split construction uses the dot col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageUnipotentBlockColumnTransformEqZe.lean#L109-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageUnipotentBlockColumnTransformEqZe.lean#L109-L120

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
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}

theorem GlobalTheory.CuspGeneric.ColSplit.dot_col {r m : ℕ} (hr : r ≤ m) (z : HiIx a r (m + 1) → Ad E) (y : LoIx a r (m + 1) → Ad E) :
    dot (eLast a (m + 1)) (Sum.elim z y ∘ (colEquiv a r (m + 1)).symm) =
      dot (eLast a (m + 1)) (Sum.elim z 0 ∘ (colEquiv a r (m + 1)).symm) := by sorry
