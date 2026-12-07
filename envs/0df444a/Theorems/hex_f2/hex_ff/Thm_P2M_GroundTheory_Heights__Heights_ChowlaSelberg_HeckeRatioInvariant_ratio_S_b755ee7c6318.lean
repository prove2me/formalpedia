-- Prove2me | Theorems.hex_f2.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_ratio_S_b755ee7c6318
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_ratio_S_b755ee7c6318
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:11.531561+00:00
-- url     : https://prove2.me/theorems/f2ff6b35-28c7-5411-8d96-8a6c4dc16585
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant ratio S b755ee7c6318: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant ratio S b755ee7c6318
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant ratio S b755ee7c6318 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant ratio S b755ee7c6318 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L103-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L103-L123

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_ratio_S_b755ee7c6318 (n : ℕ+) (τ : ℍ) (j b k : ℕ) (h : j * b + 1 = (n : ℕ) * k) :
    discriminant (divPoint n j (ModularGroup.S • τ)) / discriminant (ModularGroup.S • τ) =
      discriminant (divPoint n b τ) / discriminant τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«ratio_S» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_ratio_S_b755ee7c6318
