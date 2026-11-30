-- Prove2me | Theorems.hex_f2.hex_39.Thm_GlobalTheory_CompanionTheory_TorusSymbol_lop_lw
-- name    : GlobalTheory.CompanionTheory.TorusSymbol.lop_lw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:59:11.749166+00:00
-- url     : https://prove2.me/theorems/f239946e-f40b-5291-9848-58eef951f8a7
-- title:
--   Torus Symbol: lop lw
-- statement:
--   The Torus Symbol construction uses the lop lw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BetaWeightOfTorusFacts.lean#L75-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BetaWeightOfTorusFacts.lean#L75-L106

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_d3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BetaWeightOfTorusFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusSymbol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.TorusSymbol.lop_lw (H : HolFacts) (μ : Fin n → ℤ) (c : Fin n) (w : List (Fin n × Fin n)) :
    lop (Matrix.single c c 1) (lw w (PhiO μ)) =
      ((((μ c : ℤ) : ℝ) + wtL c w : ℝ) : ℂ) • lw w (PhiO μ) := by sorry
