-- Prove2me | Theorems.hex_fa.hex_0c.Thm_GlobalTheory_T_simple_lowering_pow_mem_ideal
-- name    : GlobalTheory.T.simple_lowering_pow_mem_ideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:08:58.380132+00:00
-- url     : https://prove2.me/theorems/fa0c6d98-297f-593d-9c1f-67279fbb9be3
-- title:
--   T: simple lowering pow mem ideal
-- statement:
--   The T construction uses the simple lowering pow mem ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_80.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.simple_lowering_pow_mem_ideal : ∀ {n : ℕ} (i j : Fin n) (x : U n), (j : ℕ) = i + 1 → ∃ N : ℕ, e (j, i) ^ N * x ∈ Jp n := by sorry
