-- Prove2me | Theorems.hex_f8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_eq_zero_of_mem_63211e577a04
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_eq_zero_of_mem_63211e577a04
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:37.421403+00:00
-- url     : https://prove2.me/theorems/f85466e0-f6e6-5cf9-aedc-6e4895c449f2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval eq zero of mem 63211e577a04: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval eq zero of mem 63211e577a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval eq zero of mem 63211e577a04 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval eq zero of mem 63211e577a04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L132-L140

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_eq_zero_of_mem_63211e577a04 {y : (Σ k, ι k) → Ω} {g : MRing ι} (hg : g ∈ mCoordIdeal y) : aeval y g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«aeval_eq_zero_of_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_eq_zero_of_mem_63211e577a04
