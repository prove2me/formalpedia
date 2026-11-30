-- Prove2me | Theorems.hex_de.hex_6a.Thm_GlobalTheory_CompanionTheory_GlLowest_mem_span_of_weight
-- name    : GlobalTheory.CompanionTheory.GlLowest.mem_span_of_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:29.992256+00:00
-- url     : https://prove2.me/theorems/de6ac113-2384-5053-94e4-d8181e8e79cc
-- title:
--   Gl Lowest: mem span of weight
-- statement:
--   The Gl Lowest construction uses the mem span of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L217-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L217-L259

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

theorem GlobalTheory.CompanionTheory.GlLowest.mem_span_of_weight (hL : IsGlRep L) {μ η : Fin n → ℝ} (hd : ∀ a, L a a Φ = (μ a : ℂ) • Φ)
    {x : M} (hx : x ∈ raiseSpan L Φ) (hη : ∀ c, L c c x = (η c : ℂ) • x) :
    x ∈ Submodule.span ℂ {y | ∃ r, IsRaising r ∧ μ + wt r = η ∧ y = lword L r Φ} := by sorry
