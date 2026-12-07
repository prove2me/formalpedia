-- Prove2me | Theorems.hex_ec.hex_e2.Thm_GlobalTheory_CompanionTheory_BZRes_ClosedOrbit_eLast_vecMul
-- name    : GlobalTheory.CompanionTheory.BZRes.ClosedOrbit.eLast_vecMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:38.130765+00:00
-- url     : https://prove2.me/theorems/ece2081a-6b98-50d6-8821-d3df4e03ef3e
-- title:
--   Closed Orbit: e Last vec Mul
-- statement:
--   The Closed Orbit construction uses the e Last vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedDoubleCosetCriterion.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedDoubleCosetCriterion.lean#L11-L14

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_74.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDoubleCosetCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.ClosedOrbit

theorem GlobalTheory.CompanionTheory.BZRes.ClosedOrbit.eLast_vecMul {k : Type} [Field k] (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :
    vecMul (eLast k n) M = M (Fin.last n) := by sorry
