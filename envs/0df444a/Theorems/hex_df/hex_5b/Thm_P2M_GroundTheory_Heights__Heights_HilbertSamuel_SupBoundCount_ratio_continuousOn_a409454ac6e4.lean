-- Prove2me | Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_continuousOn_a409454ac6e4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_continuousOn_a409454ac6e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:05.004026+00:00
-- url     : https://prove2.me/theorems/df5b6c6f-30e6-5a76-b696-616eedf1154e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio continuous On a409454ac6e4: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio continuous On a409454ac6e4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio continuous On a409454ac6e4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio continuous On a409454ac6e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L105-L109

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_continuousOn_a409454ac6e4 (d : HSMBlockDatum D K ι Ω) (f : MRing ι) (n : ℕ) :
    ContinuousOn (fun z => ‖eval z (map (Int.castRingHom ℂ) f)‖ / d.A.h z ^ n)
      {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«ratio_continuousOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_continuousOn_a409454ac6e4
