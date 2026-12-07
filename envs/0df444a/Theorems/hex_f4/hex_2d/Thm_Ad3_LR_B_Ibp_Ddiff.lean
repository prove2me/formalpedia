-- Prove2me | Theorems.hex_f4.hex_2d.Thm_Ad3_LR_B_Ibp_Ddiff
-- name    : Ad3.LR.B.Ibp.Ddiff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:55.641264+00:00
-- url     : https://prove2.me/theorems/f42d9f2b-4a35-5c00-9524-709f15a2a225
-- title:
--   Ibp: Ddiff
-- statement:
--   The Ibp construction uses the Ddiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L144-L148

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp

theorem Ad3.LR.B.Ibp.Ddiff (Ψ : M23 → ℂ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (h : M22) (E0 : M23) (k : ℕ) :
    Differentiable ℝ (fun x => iteratedFDeriv ℝ k Ψ (Pm h x) (fun _ => E0)) := by sorry
