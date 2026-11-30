-- Prove2me | Theorems.hex_df.hex_a7.Thm_GlobalTheory_CompanionTheory_Hilb_mem_datum_space_iff_range
-- name    : GlobalTheory.CompanionTheory.Hilb.mem_datum_space_iff_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:45:02.368343+00:00
-- url     : https://prove2.me/theorems/dfa79cb2-39d7-57a9-bcb9-ca49d537d23c
-- title:
--   Hilb: mem datum space iff range
-- statement:
--   The Hilb construction uses the mem datum space iff range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterFormulaOfDiscreteSeriesDatum.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterFormulaOfDiscreteSeriesDatum.lean#L21-L31

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}

theorem GlobalTheory.CompanionTheory.Hilb.mem_datum_space_iff_range (hP : IsPsiFor ε lam T Ψ) (x : L2 ε) :
    x ∈ V1 ε Ψ ↔ ∃ v : T.V, x = uniformisationL2 ε Ψ T.w v := by sorry
