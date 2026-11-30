-- Prove2me | Theorems.hex_dd.hex_04.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:52:24.146271+00:00
-- url     : https://prove2.me/theorems/dd04ceee-7144-46c3-940a-6a4e4911d365
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre Vec update 3762d61b9f62: P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre Vec update 3762d61b9f62
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre Vec update 3762d61b9f62 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre Vec update 3762d61b9f62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L27-L38

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62 [DecidableEq K] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (k : K)
    (i : ι k) :
    segreVec y (Function.update c k i) = y ⟨k, i⟩ * ∏ l ∈ Finset.univ \ {k}, y ⟨l, c l⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BirationalJoin».«segreVec_update» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62
