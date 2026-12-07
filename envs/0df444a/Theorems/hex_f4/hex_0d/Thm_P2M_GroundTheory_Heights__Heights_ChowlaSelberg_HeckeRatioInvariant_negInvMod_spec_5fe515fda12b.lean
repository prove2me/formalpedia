-- Prove2me | Theorems.hex_f4.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_negInvMod_spec_5fe515fda12b
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_negInvMod_spec_5fe515fda12b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:39.459587+00:00
-- url     : https://prove2.me/theorems/f40d4d1b-5081-562b-bbe2-ab1258c61463
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant neg Inv Mod spec 5fe515fda12b: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant neg Inv Mod spec 5fe515
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant neg Inv Mod spec 5fe515fda12b construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant neg Inv Mod spec 5fe515fda12b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L74-L91

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_negInvMod_spec_5fe515fda12b {p : ℕ} [Fact p.Prime] {j : ℕ} (h0 : 0 < j) (hj : j < p) :
    0 < negInvMod p j ∧ negInvMod p j < p ∧ p ∣ j * negInvMod p j + 1 ∧
      negInvMod p (negInvMod p j) = j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«negInvMod_spec» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_negInvMod_spec_5fe515fda12b
