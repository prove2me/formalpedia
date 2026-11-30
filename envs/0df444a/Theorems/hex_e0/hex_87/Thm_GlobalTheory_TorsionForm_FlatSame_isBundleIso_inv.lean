-- Prove2me | Theorems.hex_e0.hex_87.Thm_GlobalTheory_TorsionForm_FlatSame_isBundleIso_inv
-- name    : GlobalTheory.TorsionForm.FlatSame.isBundleIso_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:10:01.399743+00:00
-- url     : https://prove2.me/theorems/e087b429-8390-5b6c-929d-fd76c6fd196a
-- title:
--   Flat Same: is Bundle Iso inv
-- statement:
--   The Flat Same construction uses the is Bundle Iso inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L24-L33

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

theorem GlobalTheory.TorsionForm.FlatSame.isBundleIso_inv {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j j' : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ} (h : IsBundleIso B τ M j j' φ) :
    IsBundleIso B τ M j' j (fun P => (φ P)⁻¹) := by sorry
