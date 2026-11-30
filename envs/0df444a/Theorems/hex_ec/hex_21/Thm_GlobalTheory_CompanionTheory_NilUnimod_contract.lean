-- Prove2me | Theorems.hex_ec.hex_21.Thm_GlobalTheory_CompanionTheory_NilUnimod_contract
-- name    : GlobalTheory.CompanionTheory.NilUnimod.contract
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:05:44.04015+00:00
-- url     : https://prove2.me/theorems/ec216de2-de85-5610-adc4-6a6bfb0fd24d
-- title:
--   Nil Unimod: contract
-- statement:
--   The Nil Unimod construction uses the contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L320-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L320-L361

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

theorem GlobalTheory.CompanionTheory.NilUnimod.contract {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (h12 : W₁ ≤ W₂) (N : Subgroup (G n))
    (hN : (N : Set (G n)) = nilSet W₁ W₂) (u : N) (C : Set N) (hC : C ∈ 𝓝 (1 : N)) :
    ∃ φ : N ≃* N, Continuous φ ∧ Continuous φ.symm ∧ φ u ∈ C := by sorry
