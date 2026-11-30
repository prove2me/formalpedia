-- Prove2me | Theorems.hex_ed.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_prod_mem_pow_dee005d897c2
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_prod_mem_pow_dee005d897c2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:15:15.315328+00:00
-- url     : https://prove2.me/theorems/ed114814-b876-4413-af8c-8f624c5db994
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon prod mem pow dee005d897c2: P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon prod mem pow dee005d897c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon prod mem pow dee005d897c2 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Charts In Colon prod mem pow dee005d897c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PChartsInColon.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PChartsInColon.lean#L17-L25

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_e1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PChartsInColon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u
open scoped Pointwise
variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_prod_mem_pow_dee005d897c2 {ι : Type*} (M : Submodule A L) (s : Finset ι) (x : ι → L)
    (hx : ∀ i ∈ s, x i ∈ M) : ∏ i ∈ s, x i ∈ M ^ s.card := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ChartsInColon».«prod_mem_pow» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ChartsInColon_prod_mem_pow_dee005d897c2
