-- Prove2me | Theorems.hex_e8.hex_69.Thm_GlobalTheory_CompanionTheory_LatticeUnit_natCast_dvd_pow
-- name    : GlobalTheory.CompanionTheory.LatticeUnit.natCast_dvd_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:07.908904+00:00
-- url     : https://prove2.me/theorems/e869ab06-da60-592d-b449-73a6d11bd899
-- title:
--   Lattice Unit: nat Cast dvd pow
-- statement:
--   The Lattice Unit construction uses the nat Cast dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeNatDividesLPow.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeNatDividesLPow.lean#L9-L16

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_51.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeNatDividesLPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeUnit

theorem GlobalTheory.CompanionTheory.LatticeUnit.natCast_dvd_pow :
    ∀ {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ) (m : ℕ),
      Lat.Hyp f ξ l m → ∀ n : ℕ, n ≠ 0 →
        ∃ (k : ℕ) (u : Lat.A f ξ l M), (n : Lat.A f ξ l M) * u = (l : Lat.A f ξ l M) ^ k := by sorry
