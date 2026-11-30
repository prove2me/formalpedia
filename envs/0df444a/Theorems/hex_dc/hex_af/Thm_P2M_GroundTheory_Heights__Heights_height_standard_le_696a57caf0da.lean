-- Prove2me | Theorems.hex_dc.hex_af.Thm_P2M_GroundTheory_Heights__Heights_height_standard_le_696a57caf0da
-- name    : P2M_GroundTheory_Heights__Heights_height_standard_le_696a57caf0da
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:54:05.414804+00:00
-- url     : https://prove2.me/theorems/dcafeb44-947d-510f-8254-afcf23ea71fc
-- title:
--   P2 M Ground Theory Heights  Heights height standard le 696a57caf0da: P2 M Ground Theory Heights  Heights height standard le 696a57caf0da
-- statement:
--   The P2 M Ground Theory Heights  Heights height standard le 696a57caf0da construction uses the P2 M Ground Theory Heights  Heights height standard le 696a57caf0da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L48-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseHeight.lean#L48-L147

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_height_standard_le_696a57caf0da (z : Cone n (AlgebraicClosure ℚ)) (hz : BlockNonzero z) {δ : ℕ}
    (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hint : ∀ k i, IsIntegral ℤ ((δ : AlgebraicClosure ℚ) * z k i))
    (harch : ∀ (σ : AlgebraicClosure ℚ →+* ℂ) k i, ‖σ (z k i)‖ ≤ R) :
    height (HermLine.standard n) z ≤ ∑ k, (Real.log δ + Real.log (Real.sqrt (n k + 1) * R)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«height_standard_le» := P2M_GroundTheory_Heights__Heights_height_standard_le_696a57caf0da
