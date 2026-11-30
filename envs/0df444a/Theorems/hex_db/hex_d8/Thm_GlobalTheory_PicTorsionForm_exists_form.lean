-- Prove2me | Theorems.hex_db.hex_d8.Thm_GlobalTheory_PicTorsionForm_exists_form
-- name    : GlobalTheory.PicTorsionForm.exists_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:03.064227+00:00
-- url     : https://prove2.me/theorems/dbd8e89d-0a50-4a02-b47e-55209e520557
-- title:
--   Pic Torsion Form: exists form
-- statement:
--   The Pic Torsion Form construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultilinearFormOfPicTorsion.lean#L46-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultilinearFormOfPicTorsion.lean#L46-L76

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFormOfPicTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PicTorsionForm
open CommRing Module
variable {B : Type} [CommRing B]

theorem GlobalTheory.PicTorsionForm.exists_form : ∀ (B : Type) [CommRing B] (q : ℕ) (c : CommRing.Pic B), c ^ q = 1 →
    ∃ φ : MultilinearMap B (fun _ : Fin q => CommRing.Pic.AsModule c) B,
      ∀ p : Ideal B, p.IsPrime → ∃ e : CommRing.Pic.AsModule c, φ (fun _ => e) ∉ p := by sorry
