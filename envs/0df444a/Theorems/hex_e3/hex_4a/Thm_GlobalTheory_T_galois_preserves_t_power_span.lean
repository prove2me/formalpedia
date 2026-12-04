-- Prove2me | Theorems.hex_e3.hex_4a.Thm_GlobalTheory_T_galois_preserves_t_power_span
-- name    : GlobalTheory.T.galois_preserves_t_power_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:37:43.057814+00:00
-- url     : https://prove2.me/theorems/e34a92aa-a09c-5160-a011-82f9b00c269b
-- title:
--   T: galois preserves t power span
-- statement:
--   The T construction uses the galois preserves t power span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisPreservesTPowerSpanStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisPreservesTPowerSpanStatement.lean#L6-L7

import Mathlib
import Definitions.hex_93.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesTPowerSpan
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_b6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesTPowerSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galois_preserves_t_power_span : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (k : ℕ) (g : K.fixingSubgroup), Ideal.span {tBdR l ^ k} ≤ (Ideal.span {tBdR l ^ k}).comap (Lat.gP l g) := by sorry
