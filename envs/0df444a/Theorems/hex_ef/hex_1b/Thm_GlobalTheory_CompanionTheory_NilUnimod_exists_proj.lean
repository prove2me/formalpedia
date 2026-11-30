-- Prove2me | Theorems.hex_ef.hex_1b.Thm_GlobalTheory_CompanionTheory_NilUnimod_exists_proj
-- name    : GlobalTheory.CompanionTheory.NilUnimod.exists_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:32.789524+00:00
-- url     : https://prove2.me/theorems/ef1b45d0-7127-509a-b6f5-6f189729d2bf
-- title:
--   Nil Unimod: exists proj
-- statement:
--   The Nil Unimod construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L103-L111

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NilUnimod.exists_proj (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Mat n, (∀ v, P *ᵥ v ∈ W) ∧ ∀ v ∈ W, P *ᵥ v = v := by sorry
