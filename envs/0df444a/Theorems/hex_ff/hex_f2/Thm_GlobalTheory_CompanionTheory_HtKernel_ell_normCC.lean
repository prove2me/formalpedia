-- Prove2me | Theorems.hex_ff.hex_f2.Thm_GlobalTheory_CompanionTheory_HtKernel_ell_normCC
-- name    : GlobalTheory.CompanionTheory.HtKernel.ell_normCC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:10.443129+00:00
-- url     : https://prove2.me/theorems/fff249f3-e54e-58a8-899d-2d53bb69dd37
-- title:
--   Ht Kernel: ell norm CC
-- statement:
--   The Ht Kernel construction uses the ell norm CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L301-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L301-L306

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

theorem GlobalTheory.CompanionTheory.HtKernel.ell_normCC {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (σ : E ≃ₐ[F] E) {f : CC E n} (hf : Ell σ f) : Ell σ (normCC f) := by sorry
