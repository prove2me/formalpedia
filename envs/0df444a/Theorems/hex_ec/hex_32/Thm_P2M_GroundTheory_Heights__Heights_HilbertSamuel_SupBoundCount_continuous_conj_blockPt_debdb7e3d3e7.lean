-- Prove2me | Theorems.hex_ec.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conj_blockPt_debdb7e3d3e7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conj_blockPt_debdb7e3d3e7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:23.135884+00:00
-- url     : https://prove2.me/theorems/ec32bd92-9371-540d-9c15-c59fbf3713ee
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj block Pt debdb7e3d3e7: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj block Pt de
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj block Pt debdb7e3d3e7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj block Pt debdb7e3d3e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L63-L69

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conj_blockPt_debdb7e3d3e7 {β : Type*} [TopologicalSpace β] (d : HSMBlockDatum D K ι Ω)
    {Φ : ((Σ k, ι k) → ℂ) → β} (hc : ContinuousOn Φ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})
    (hinv : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) → Φ (fun p => c p.1 * z p) = Φ z) :
    Continuous fun x => Φ (conjPt (blockPt d x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«continuous_conj_blockPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conj_blockPt_debdb7e3d3e7
