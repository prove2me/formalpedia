-- Prove2me | Theorems.hex_e5.hex_07.Thm_GlobalTheory_CompanionTheory_Cutoff_mem_cutSet_of_mem
-- name    : GlobalTheory.CompanionTheory.Cutoff.mem_cutSet_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:27.63761+00:00
-- url     : https://prove2.me/theorems/e50767ef-67ce-5276-a4b8-e6cf43cd0035
-- title:
--   Cutoff: mem cut Set of mem
-- statement:
--   The Cutoff construction uses the mem cut Set of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MahlerBoundOfDegree.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MahlerBoundOfDegree.lean#L39-L52

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cutoff

theorem GlobalTheory.CompanionTheory.Cutoff.mem_cutSet_of_mem (hR : DegRat) {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} {τ : ℝ}
    (g : GL (Fin n) E) {x : GA E n} (hx : x ∈ cutSet E n τ) : ratGL E n g * x ∈ cutSet E n τ := by sorry
