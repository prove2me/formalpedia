-- Prove2me | Theorems.hex_e9.hex_12.Thm_GlobalTheory_TorsionForm_FlatSame_isIsometry_inv
-- name    : GlobalTheory.TorsionForm.FlatSame.isIsometry_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:10:02.796396+00:00
-- url     : https://prove2.me/theorems/e9120255-9d5e-5d61-bae0-49764c6dee36
-- title:
--   Flat Same: is Isometry inv
-- statement:
--   The Flat Same construction uses the is Isometry inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L35-L42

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

theorem GlobalTheory.TorsionForm.FlatSame.isIsometry_inv {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {h h' : Pt E g → ℝ} {φ : Pt E g → ℂ} (hφ : ∀ P ∈ cov B g, φ P ≠ 0)
    (hi : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsIsometry B h h' φ) :
    GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsIsometry B h' h (fun P => (φ P)⁻¹) := by sorry
