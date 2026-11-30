-- Prove2me | Theorems.hex_e9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:12:02.540439+00:00
-- url     : https://prove2.me/theorems/e934d3d5-acb7-5463-8864-1ad84186fb1b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval div of is Homogeneous 66bb37b71342: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval div of i
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval div of is Homogeneous 66bb37b71342 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval div of is Homogeneous 66bb37b71342 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L33-L37

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342 {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} (l : Fin (D + 1) → Ω)
    (k : Fin (D + 1)) {F : MvPolynomial (Fin (D + 1)) ℚ} {e : ℕ} (hF : F.IsHomogeneous e) :
    aeval (fun i => l i / l k) F = (l k)⁻¹ ^ e * aeval l F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«aeval_div_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342
