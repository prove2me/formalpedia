-- Prove2me | Theorems.hex_ed.hex_34.Thm_GlobalTheory_CompanionTheory_RgDsHilb_stepIrred_of_stepDatum
-- name    : GlobalTheory.CompanionTheory.RgDsHilb.stepIrred_of_stepDatum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:19.711085+00:00
-- url     : https://prove2.me/theorems/ed348071-be6f-50d7-a4e4-4c1fe15dea45
-- title:
--   Rg Ds Hilb: step Irred of step Datum
-- statement:
--   The Rg Ds Hilb construction uses the step Irred of step Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleOfDiscreteSeriesDatum.lean#L61-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleOfDiscreteSeriesDatum.lean#L61-L108

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleOfDiscreteSeriesDatum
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDsHilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs PositivityTheory.RgDs.Hilb
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgDsHilb.stepIrred_of_stepDatum : StepDatum → StepIrred := by sorry
