-- Prove2me | Theorems.hex_ee.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integrand_split_c8867dc4ca34
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integrand_split_c8867dc4ca34
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:06.976545+00:00
-- url     : https://prove2.me/theorems/eef4aa38-ae24-5407-8765-8a9286b4012c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integrand split c8867dc4ca34: P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integrand split c8867dc4ca34
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integrand split c8867dc4ca34 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Power Integral integrand split c8867dc4ca34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPowerIntegral.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPowerIntegral.lean#L22-L26

import Mathlib
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_ec.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPowerIntegral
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
open MeasureTheory Set Real
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integrand_split_c8867dc4ca34 (a s u t : ℝ) :
    u ^ (s - 1) * exp (-((t ^ 2 + a ^ 2) * u)) =
      (u ^ (s - 1) * exp (-(a ^ 2 * u))) * exp (-u * t ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PowerIntegral».«integrand_split» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PowerIntegral_integrand_split_c8867dc4ca34
