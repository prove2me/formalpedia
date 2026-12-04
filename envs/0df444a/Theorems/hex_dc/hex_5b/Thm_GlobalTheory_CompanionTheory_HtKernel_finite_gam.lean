-- Prove2me | Theorems.hex_dc.hex_5b.Thm_GlobalTheory_CompanionTheory_HtKernel_finite_gam
-- name    : GlobalTheory.CompanionTheory.HtKernel.finite_gam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:24:03.180403+00:00
-- url     : https://prove2.me/theorems/dc5bebbb-7124-55d0-909a-b4ccbfc23623
-- title:
--   Ht Kernel: finite gam
-- statement:
--   The Ht Kernel construction uses the finite gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L14-L26

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
variable (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.HtKernel.finite_gam (θ : Twist μ) {D C : Set (G1 K n)} (hD : IsCompact D) (hC : IsCompact C) :
    {γ : Gam K n | ∃ x ∈ D, x⁻¹ * (γ : G1 K n) * θ.e x ∈ C}.Finite := by sorry
