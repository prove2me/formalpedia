-- Prove2me | Theorems.hex_f3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_S_smul_0becc60807fd
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_S_smul_0becc60807fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:24.423214+00:00
-- url     : https://prove2.me/theorems/f3ad9737-f952-5fa7-bfd6-8bcf21f7459d
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant S smul 0becc60807fd: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant S smul
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant S smul 0becc60807fd construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant S smul 0becc60807fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L96-L101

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_S_smul_0becc60807fd (τ : ℍ) :
    discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 * discriminant τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«discriminant_S_smul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_S_smul_0becc60807fd
