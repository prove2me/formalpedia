-- Prove2me | Theorems.hex_f2.hex_c3.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_setLIntegral_comp_mul
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.setLIntegral_comp_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:12.969634+00:00
-- url     : https://prove2.me/theorems/f2c37a65-e573-48c2-9a89-f0a359980798
-- title:
--   Hyp: set LIntegral comp mul
-- statement:
--   The Hyp construction uses the set LIntegral comp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L207-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L207-L214

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.setLIntegral_comp_mul (h : Hyp ν u L D Λ E S) (X : V) (H : G → ℝ≥0∞) :
    ∫⁻ g in E, H (u X * g) ∂μ = ∫⁻ g, E.indicator 1 (u (-X) * g) * H g ∂μ := by sorry
