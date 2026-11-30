-- Prove2me | Theorems.hex_e9.hex_8f.Thm_GlobalTheory_TorsionForm_Leibniz_fderiv_fst_smul
-- name    : GlobalTheory.TorsionForm.Leibniz.fderiv_fst_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:31.221939+00:00
-- url     : https://prove2.me/theorems/e98f932a-8007-509b-bf6d-1b9671d107c9
-- title:
--   Leibniz: fderiv fst smul
-- statement:
--   The Leibniz construction uses the fderiv fst smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L14-L23

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ}

theorem GlobalTheory.TorsionForm.Leibniz.fderiv_fst_smul {φ : E → ℂ} {σ : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℝ φ P.1) (hσ : DifferentiableAt ℝ σ P) (w : Pt E g) :
    fderiv ℝ (fun Q : Pt E g => φ Q.1 • σ Q) P w =
      φ P.1 • fderiv ℝ σ P w + fderiv ℝ φ P.1 w.1 • σ P := by sorry
