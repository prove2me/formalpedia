-- Prove2me | Theorems.hex_e9.hex_35.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_eq_const_of_hasSum_cc666ca2e015
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_eq_const_of_hasSum_cc666ca2e015
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:52.198679+00:00
-- url     : https://prove2.me/theorems/e9356007-065c-53ed-9e99-077880215adb
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion eq const of has Sum cc666ca2e015: P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion eq const of has Sum cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion eq const of has Sum cc666ca2e015 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion eq const of has Sum cc666ca2e015 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L132-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L132-L156

import Mathlib
import Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
open scoped Real MatrixGroups Manifold
local notation "𝕢" => Function.Periodic.qParam
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_eq_const_of_hasSum_cc666ca2e015 {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) {a : PowerSeries ℤ} {B : ℝ}
    (h : ∀ τ : ℍ, B < τ.im → HasSum (term a (𝕢 1 τ)) (f τ)) (τ : ℍ) :
    f τ = a.coeff 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«LevelOneQExpansion».«eq_const_of_hasSum» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_eq_const_of_hasSum_cc666ca2e015
