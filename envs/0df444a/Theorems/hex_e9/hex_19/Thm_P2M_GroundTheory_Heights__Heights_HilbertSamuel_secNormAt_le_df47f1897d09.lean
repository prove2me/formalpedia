-- Prove2me | Theorems.hex_e9.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_le_df47f1897d09
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_le_df47f1897d09
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:08.471608+00:00
-- url     : https://prove2.me/theorems/e919767f-99fc-5637-932c-806cf664f555
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At le df47f1897d09: P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At le df47f1897d09
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At le df47f1897d09 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel sec Norm At le df47f1897d09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean#L35-L37

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_le_df47f1897d09 {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {c : ℝ} {s : Ω} {z : (Σ k, ι k) → ℂ}
    (hc : 0 ≤ c) (hs : IsBoundedAt y A τ c s z) : secNormAt y A τ s z ≤ c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«secNormAt_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_secNormAt_le_df47f1897d09
