-- Prove2me | Theorems.hex_e9.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isOpen_nbhd_b6b9f8ad2648
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isOpen_nbhd_b6b9f8ad2648
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:57.163637+00:00
-- url     : https://prove2.me/theorems/e91d6ecb-b5a9-5444-b6b2-98f635cf314d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Open nbhd b6b9f8ad2648: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Open nbhd b6b9f8ad2648
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Open nbhd b6b9f8ad2648 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback is Open nbhd b6b9f8ad2648 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L162-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L162-L162

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isOpen_nbhd_b6b9f8ad2648 (x : d.R.X) : IsOpen (nbhd d x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«isOpen_nbhd» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_isOpen_nbhd_b6b9f8ad2648
