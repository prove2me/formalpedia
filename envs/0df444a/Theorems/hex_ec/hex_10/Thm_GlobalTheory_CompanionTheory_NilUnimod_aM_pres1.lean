-- Prove2me | Theorems.hex_ec.hex_10.Thm_GlobalTheory_CompanionTheory_NilUnimod_aM_pres1
-- name    : GlobalTheory.CompanionTheory.NilUnimod.aM_pres1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:03:56.936141+00:00
-- url     : https://prove2.me/theorems/ec10df73-3f87-5007-92d3-6c13f36b2f55
-- title:
--   Nil Unimod: a M pres1
-- statement:
--   The Nil Unimod construction uses the a M pres1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L278-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L278-L286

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

theorem GlobalTheory.CompanionTheory.NilUnimod.aM_pres1 {W₁ : Submodule ℂ (Fin n → ℂ)} {P Q R : Mat n} (h : Tri P Q R)
    (h1 : ∀ v, v ∈ W₁ ↔ Q *ᵥ v = 0 ∧ R *ᵥ v = 0) (t s : ℂ) :
    ∀ v ∈ W₁, aM P Q R t s *ᵥ v ∈ W₁ := by sorry
