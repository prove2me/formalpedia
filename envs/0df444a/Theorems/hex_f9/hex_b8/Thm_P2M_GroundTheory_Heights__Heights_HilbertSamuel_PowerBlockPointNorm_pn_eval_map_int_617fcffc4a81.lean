-- Prove2me | Theorems.hex_f9.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_eval_map_int_617fcffc4a81
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_eval_map_int_617fcffc4a81
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:47.867242+00:00
-- url     : https://prove2.me/theorems/f9b8106b-b70a-5782-9922-a6f7c775d5b2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn eval map int 617fcffc4a81: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn eval map int 617fcf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn eval map int 617fcffc4a81 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn eval map int 617fcffc4a81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L113-L115

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_eval_map_int_617fcffc4a81 {σ : Type*} (z : σ → ℂ) (f : MvPolynomial σ ℤ) :
    eval z (map (Int.castRingHom ℂ) f) = aeval z f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«pn_eval_map_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_eval_map_int_617fcffc4a81
