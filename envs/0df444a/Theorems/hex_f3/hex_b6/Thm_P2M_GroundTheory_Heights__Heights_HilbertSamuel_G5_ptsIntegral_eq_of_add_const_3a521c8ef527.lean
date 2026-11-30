-- Prove2me | Theorems.hex_f3.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_eq_of_add_const_3a521c8ef527
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_eq_of_add_const_3a521c8ef527
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:06.01413+00:00
-- url     : https://prove2.me/theorems/f3b6519b-e53f-5515-9367-3fe033773ab5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral eq of add const 3a521c8ef527: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral eq of add const 3a521c8ef527
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral eq of add const 3a521c8ef527 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral eq of add const 3a521c8ef527 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L25-L43

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_eq_of_add_const_3a521c8ef527 {e : ℕ} (P : Ideal (MRing ι)) (φ ψ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    (h : ∀ j, ∃ b : ℝ, ∀ z ∈ mcPts P, φ j z = ψ j z + b) (g : ((Σ k, ι k) → ℂ) → ℝ) :
    ptsIntegral P φ g = ptsIntegral P ψ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«ptsIntegral_eq_of_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_eq_of_add_const_3a521c8ef527
