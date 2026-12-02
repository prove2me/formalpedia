-- Prove2me | Theorems.hex_fa.hex_62.Thm_GlobalTheory_TorsionForm_FlatSame_isFactor_transl
-- name    : GlobalTheory.TorsionForm.FlatSame.isFactor_transl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:10:01.414045+00:00
-- url     : https://prove2.me/theorems/fa62513d-8a47-542b-bc91-12c8192b1b46
-- title:
--   Flat Same: is Factor transl
-- statement:
--   The Flat Same construction uses the is Factor transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L9-L22

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumUniquenessOnSimplyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix GlobalTheory.TorsionForm GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatSame

theorem GlobalTheory.TorsionForm.FlatSame.isFactor_transl {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {M : Submodule ℤ (Fl g)}
    {j : Fl g → Pt E g → ℂ} (hj : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsFactor B τ M j) (x : Fl g) :
    GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsFactor B τ M (translPullFactor τ x j) := by sorry
