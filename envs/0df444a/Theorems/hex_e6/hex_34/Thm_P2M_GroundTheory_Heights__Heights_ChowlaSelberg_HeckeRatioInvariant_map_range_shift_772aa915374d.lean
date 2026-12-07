-- Prove2me | Theorems.hex_e6.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_shift_772aa915374d
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_shift_772aa915374d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:10.568489+00:00
-- url     : https://prove2.me/theorems/e634b8e2-4e93-5079-af15-d2b7223cd6df
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range shift 772aa915374d: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range shift 772aa915
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range shift 772aa915374d construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant map range shift 772aa915374d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L39-L44

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_shift_772aa915374d (g : ℕ → ℂ) (m : ℕ) (h : g m = g 0) :
    (Multiset.range m).map (fun a ↦ g (a + 1)) = (Multiset.range m).map g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«map_range_shift» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_shift_772aa915374d
