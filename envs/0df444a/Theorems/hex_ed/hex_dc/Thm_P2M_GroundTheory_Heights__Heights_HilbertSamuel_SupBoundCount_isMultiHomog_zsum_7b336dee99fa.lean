-- Prove2me | Theorems.hex_ed.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_zsum_7b336dee99fa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_zsum_7b336dee99fa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:32:02.251685+00:00
-- url     : https://prove2.me/theorems/eddcd147-761a-5be2-9ae1-e0636e5d2f17
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog zsum 7b336dee99fa: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog zsum 7b336dee99fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog zsum 7b336dee99fa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog zsum 7b336dee99fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L236-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L236-L241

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_zsum_7b336dee99fa {r : ℕ} (f : Fin r → MRing ι) (m : Fin r → ℤ) {e : K → ℕ}
    (hf : ∀ k, IsMultiHomog (f k) e) : IsMultiHomog (∑ k, m k • f k) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«isMultiHomog_zsum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_zsum_7b336dee99fa
