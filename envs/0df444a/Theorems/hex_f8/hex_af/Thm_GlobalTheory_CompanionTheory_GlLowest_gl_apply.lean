-- Prove2me | Theorems.hex_f8.hex_af.Thm_GlobalTheory_CompanionTheory_GlLowest_gl_apply
-- name    : GlobalTheory.CompanionTheory.GlLowest.gl_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:25.310906+00:00
-- url     : https://prove2.me/theorems/f8afccf8-6814-5c5a-bbaf-0223c1b7dcb9
-- title:
--   Gl Lowest: gl apply
-- statement:
--   The Gl Lowest construction uses the gl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L56-L62

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}

theorem GlobalTheory.CompanionTheory.GlLowest.gl_apply (hL : IsGlRep L) (a b c d : Fin n) (y : M) :
    L a b (L c d y) = L c d (L a b y) +
      ((if b = c then L a d y else 0) - (if d = a then L c b y else 0)) := by sorry
