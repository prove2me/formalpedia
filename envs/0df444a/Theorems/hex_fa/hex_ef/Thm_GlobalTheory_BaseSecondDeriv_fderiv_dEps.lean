-- Prove2me | Theorems.hex_fa.hex_ef.Thm_GlobalTheory_BaseSecondDeriv_fderiv_dEps
-- name    : GlobalTheory.BaseSecondDeriv.fderiv_dEps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:18:02.530629+00:00
-- url     : https://prove2.me/theorems/faef9b46-162b-4645-bd93-02a034668d81
-- title:
--   Base Second Deriv: fderiv d Eps
-- statement:
--   The Base Second Deriv construction uses the fderiv d Eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseCurvatureTermsSumZero.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseCurvatureTermsSumZero.lean#L25-L36

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZero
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.BaseSecondDeriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.BaseSecondDeriv.fderiv_dEps (ε : ℂ) {φ : E → ℂ} {b : E} (hφ : ContDiffAt ℝ 2 φ b) (v u : E) :
    fderiv ℝ (fun b' => dEps ε φ b' v) b u =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ φ) b u v + ε * fderiv ℝ (fderiv ℝ φ) b u (Complex.I • v)) := by sorry
