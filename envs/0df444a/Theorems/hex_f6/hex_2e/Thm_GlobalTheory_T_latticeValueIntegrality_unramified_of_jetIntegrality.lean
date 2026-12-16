-- Prove2me | Theorems.hex_f6.hex_2e.Thm_GlobalTheory_T_latticeValueIntegrality_unramified_of_jetIntegrality
-- name    : GlobalTheory.T.latticeValueIntegrality_unramified_of_jetIntegrality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:29:17.637414+00:00
-- url     : https://prove2.me/theorems/f62e3232-df94-5141-866d-05421100291e
-- title:
--   T: lattice Value Integrality unramified of jet Integrality
-- statement:
--   The T construction uses the lattice Value Integrality unramified of jet Integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralitStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralitStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_83.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeValueIntegrality_unramified_of_jetIntegrality : GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.Statement → JetInt → LatIntUnr := by sorry
