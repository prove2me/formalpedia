-- Prove2me | Theorems.hex_e4.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:23:33.599917+00:00
-- url     : https://prove2.me/theorems/e4a6ff65-d748-5a0e-a5e0-60399fcdfc94
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral coeff mem of dehom coeff mem 6044917e2575: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral coeff mem of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral coeff mem of dehom coeff mem 6044917e2575 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral coeff mem of dehom coeff mem 6044917e2575 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L52-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L52-L95

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575 {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (j : Fin (D + 1)) {N : ℕ} {F : MvPolynomial (Fin (D + 1)) ℚ} (hF : F.IsHomogeneous N) (V : Subring ℚ)
    (hG : ∀ ν, (PullFormsGeneric.dehom j F).coeff ν ∈ V) (μ : Fin (D + 1) →₀ ℕ) : F.coeff μ ∈ V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomNormPIntegral».«coeff_mem_of_dehom_coeff_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575
