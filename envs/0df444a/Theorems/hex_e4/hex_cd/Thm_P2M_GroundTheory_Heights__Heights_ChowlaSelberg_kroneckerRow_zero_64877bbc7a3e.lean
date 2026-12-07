-- Prove2me | Theorems.hex_e4.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_zero_64877bbc7a3e
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_zero_64877bbc7a3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:05.464808+00:00
-- url     : https://prove2.me/theorems/e4cdf955-8426-5ce1-bf33-5eed60d0d7d3
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row zero 64877bbc7a3e: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row zero 64877bbc7a3e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row zero 64877bbc7a3e construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Row zero 64877bbc7a3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L59-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerSplit.lean#L59-L79

import Mathlib
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_5d.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerSplit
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
open Filter Topology
open scoped Real UpperHalfPlane ModularForm
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_zero_64877bbc7a3e (τ : ℍ) {s : ℝ} (hs : 0 < s)
    (h : Summable fun n : ℤ ↦ τ.im ^ s / ‖((0 : ℤ) : ℂ) * τ + n‖ ^ (2 * s)) :
    ∑' n : ℤ, τ.im ^ s / ‖((0 : ℤ) : ℂ) * τ + n‖ ^ (2 * s) =
      2 * τ.im ^ s * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * s)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerRow_zero» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerRow_zero_64877bbc7a3e
