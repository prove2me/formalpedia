-- Prove2me | Theorems.hex_fa.hex_9b.Thm_GlobalTheory_CompanionTheory_PresRho_pow_mul_mem_Jp_of_le
-- name    : GlobalTheory.CompanionTheory.PresRho.pow_mul_mem_Jp_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:30.737678+00:00
-- url     : https://prove2.me/theorems/fa9b1528-b45f-5ef6-aacf-0d267b653897
-- title:
--   Pres Rho: pow mul mem Jp of le
-- statement:
--   The Pres Rho construction uses the pow mul mem Jp of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdeal.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdeal.lean#L42-L46

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.pow_mul_mem_Jp_of_le {F w : U n} {N N' : ℕ} (h : N ≤ N') (hw : F ^ N * w ∈ Jp n) :
    F ^ N' * w ∈ Jp n := by sorry
