-- Prove2me | Theorems.hex_e7.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_mem_cellMon_chart_f84ef2067d95
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_mem_cellMon_chart_f84ef2067d95
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:50.643176+00:00
-- url     : https://prove2.me/theorems/e76fa6f6-c588-51f8-9efc-148df09ad433
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read mem cell Mon chart f84ef2067d95: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read mem cell Mon chart f84ef2067d95
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read mem cell Mon chart f84ef2067d95 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read mem cell Mon chart f84ef2067d95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L173-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L173-L189

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_mem_cellMon_chart_f84ef2067d95 {c : ∀ k, ι k} {t : MRingOver ℚ ι} (ht : t ∈ KH.cellMon ℚ (chartCell c).1) :
    ∃ f : K → ℕ, t = ∏ k, (X ⟨k, c k⟩ : MRingOver ℚ ι) ^ f k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«mem_cellMon_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_mem_cellMon_chart_f84ef2067d95
