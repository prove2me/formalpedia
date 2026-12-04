-- Prove2me | Theorems.hex_e5.hex_62.Thm_GlobalTheory_CompanionTheory_CrisDP_wn_isDPMorphism
-- name    : GlobalTheory.CompanionTheory.CrisDP.wn_isDPMorphism
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:01.53971+00:00
-- url     : https://prove2.me/theorems/e5624492-06ad-52e9-8ebb-f995b1bdddef
-- title:
--   Cris DP: wn is DPMorphism
-- statement:
--   The Cris DP construction uses the wn is DPMorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittToAcrisIsDPMorphism.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittToAcrisIsDPMorphism.lean#L13-L27

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_d9.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittToAcrisIsDPMorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisDP

theorem GlobalTheory.CompanionTheory.CrisDP.wn_isDPMorphism : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (n : ℕ),
    IsDPMorphism (Wc.pd l r.k n) (B.DD true (base l) n) (Mid.wn r n) := by sorry
