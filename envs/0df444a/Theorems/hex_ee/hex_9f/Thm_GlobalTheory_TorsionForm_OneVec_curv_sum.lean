-- Prove2me | Theorems.hex_ee.hex_9f.Thm_GlobalTheory_TorsionForm_OneVec_curv_sum
-- name    : GlobalTheory.TorsionForm.OneVec.curv_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:25:22.726137+00:00
-- url     : https://prove2.me/theorems/ee9f1be2-70b6-5fc3-a39e-31c676340154
-- title:
--   One Vec: curv sum
-- statement:
--   The One Vec construction uses the curv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureSumOfSections.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureSumOfSections.lean#L17-L24

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvFinsetSumOfDiff
import Definitions.hex_f8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiableStatement
import Definitions.hex_42.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec

theorem GlobalTheory.TorsionForm.OneVec.curv_sum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g m : ℕ}
    {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ}
    {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin m → E) {b : E}, b ∈ B → ∀ {ι : Type} (s : Finset ι)
    (G : ι → (Fin g → ℂ) → Ext (m + m + g)), (∀ i, ContDiff ℝ ∞ (G i)) → ∀ (u : ℝ) (z : Fin g → ℂ),
    curv τ h β b u (fun y => ∑ i ∈ s, G i y) z = ∑ i ∈ s, curv τ h β b u (G i) z := by sorry
