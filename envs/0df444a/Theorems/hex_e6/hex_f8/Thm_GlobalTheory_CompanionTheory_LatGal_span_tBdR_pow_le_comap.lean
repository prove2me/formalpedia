-- Prove2me | Theorems.hex_e6.hex_f8.Thm_GlobalTheory_CompanionTheory_LatGal_span_tBdR_pow_le_comap
-- name    : GlobalTheory.CompanionTheory.LatGal.span_tBdR_pow_le_comap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:22:02.822709+00:00
-- url     : https://prove2.me/theorems/e6f84fac-9caf-533d-aa5e-f4194fa3c96a
-- title:
--   Lat Gal: span t Bd R pow le comap
-- statement:
--   The Lat Gal construction uses the span t Bd R pow le comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisPreservesTPowerSpan.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisPreservesTPowerSpan.lean#L24-L33

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_93.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesTPowerSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatGal

theorem GlobalTheory.CompanionTheory.LatGal.span_tBdR_pow_le_comap (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    (k : ℕ) (g : K.fixingSubgroup) :
    Ideal.span {tBdR l ^ k} ≤ (Ideal.span {tBdR l ^ k}).comap (Lat.gP l g) := by sorry
