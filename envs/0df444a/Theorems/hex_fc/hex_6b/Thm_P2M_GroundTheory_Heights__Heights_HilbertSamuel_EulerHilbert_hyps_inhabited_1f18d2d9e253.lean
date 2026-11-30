-- Prove2me | Theorems.hex_fc.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EulerHilbert_hyps_inhabited_1f18d2d9e253
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EulerHilbert_hyps_inhabited_1f18d2d9e253
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:34.750556+00:00
-- url     : https://prove2.me/theorems/fc6bbbd3-42db-534d-9486-3e9829bf12b0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Euler Hilbert hyps inhabited 1f18d2d9e253: P2 M Ground Theory Heights  Heights Hilbert Samuel Euler Hilbert hyps inhabited 1f18d2d9e253
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Euler Hilbert hyps inhabited 1f18d2d9e253 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Euler Hilbert hyps inhabited 1f18d2d9e253 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean#L41-L49

import Mathlib
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_7d.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEulerHilbert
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EulerHilbert_hyps_inhabited_1f18d2d9e253 :
    ∃ (p : MvPolynomial Unit ℚ) (a₀ : ℕ), NumbersDVR.IsMultiProjPrime (⊥ : Ideal (MRingOver ℚ pointIdx)) ∧
      (∀ a : Unit → ℕ, (∀ k, a₀ ≤ a k) →
        (hilbFn (⊥ : Ideal (MRingOver ℚ pointIdx)) (fun k => (a k : ℤ)) : ℚ) =
          MvPolynomial.eval (fun k => (a k : ℚ)) p) ∧
      ∀ i : ℕ, 1 ≤ i → Subsingleton (KH.cechHc pointIdx (KH.quotPart ℚ (⊥ : Ideal (MRingOver ℚ pointIdx))) 0 i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EulerHilbert».«hyps_inhabited» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EulerHilbert_hyps_inhabited_1f18d2d9e253
