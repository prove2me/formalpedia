-- Prove2me | Theorems.hex_fe.hex_0e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_IsGalIso_symm_apply
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.IsGalIso.symm_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:26:35.44713+00:00
-- url     : https://prove2.me/theorems/fe0e2c79-629c-53d5-8d12-2feecbb4e388
-- title:
--   Is Gal Iso: symm apply
-- statement:
--   The Is Gal Iso construction uses the symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L98-L100

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
variable {m}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.IsGalIso.symm_apply {φ} (hφ : m.IsGalIso φ) (τ : GK p m.K') (x : AlgebraicClosure K) :
    m.E (φ.symm τ x) = τ (m.E x) := by sorry
